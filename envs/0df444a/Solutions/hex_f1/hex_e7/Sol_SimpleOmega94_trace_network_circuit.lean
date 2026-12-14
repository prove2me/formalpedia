-- Prove2me | solution 1 for SimpleOmega94.trace_network_circuit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T14:29:36.691004+00:00
-- url     : https://prove2.me/submissions/1decf190-cbe4-4920-8620-8b8bc9346c1c

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.TraceNetworkCircuit


/-- Copy-3 delta table `δ₃(a, b, c) = 1` iff `a = b ∧ b = c`. -/
def delta3 (K : Type) [Field K] : (Fin 3 → Bool) → K :=
  fun a => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0

lemma delta3_ne_zero {K : Type} [Field K] {a : Fin 3 → Bool} (h : delta3 K a ≠ 0) :
    a 0 = a 1 ∧ a 1 = a 2 := by
  unfold delta3 at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

lemma delta3_eq_one_of_eq {K : Type} [Field K] {a : Fin 3 → Bool}
    (h01 : a 0 = a 1) (h12 : a 1 = a 2) : delta3 K a = 1 := by
  unfold delta3
  rw [if_pos ⟨h01, h12⟩]


/-! ## Section 2: Trivalent Shifted Factor-Host to `MaskedNet` Compiler -/

/-- Host graph of an unrestricted-fanout XOR-shifted trivalent factor system on `2^mu` rows. -/
structure MaskedFactorHost (mu : ℕ) where
  nVar : ℕ
  nFac : ℕ
  hnFac : 0 < nFac
  deg : Fin nFac → ℕ
  deg_le : ∀ f : Fin nFac, deg f ≤ 3
  portVar : ∀ f : Fin nFac, Fin (deg f) → Fin nVar
  portShift : ∀ f : Fin nFac, Fin (deg f) → (Fin mu → Bool)

/-- Scalar evaluation of a shifted factor host with tables `tab`. -/
def MaskedFactorHost.eval {mu : ℕ} (H : MaskedFactorHost mu) {K : Type} [Field K]
    (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K) : K :=
  ∑ y : Fin H.nVar → (Fin mu → Bool) → Bool,
    ∏ f : Fin H.nFac, ∏ x : Fin mu → Bool,
      tab f x (fun p => y (H.portVar f p) (fun k => xor (x k) (H.portShift f p k)))

section MaskedFactorCompile

variable {mu : ℕ} (H : MaskedFactorHost mu)

private abbrev MFPort := Σ f : Fin H.nFac, Fin (H.deg f)
private abbrev MFRefs (i : Fin H.nVar) := { p : MFPort H // H.portVar p.1 p.2 = i }

private def mfFanout (i : Fin H.nVar) : ℕ := Fintype.card (MFRefs H i)
private def mfRefEquiv (i : Fin H.nVar) : MFRefs H i ≃ Fin (mfFanout H i) :=
  Fintype.equivFin (MFRefs H i)

private inductive MFVert : Type
  | orig (f : Fin H.nFac)
  | copy (i : Fin H.nVar) (r : Fin (mfFanout H i - 1))

private inductive MFEdge : Type
  | root (i : Fin H.nVar)
  | chain (i : Fin H.nVar) (r : Fin (mfFanout H i - 2))
  | leaf (i : Fin H.nVar) (r : Fin (mfFanout H i)) (hk : 2 ≤ mfFanout H i)

private def mfVertEquiv :
    MFVert H ≃ Fin H.nFac ⊕ (Σ i : Fin H.nVar, Fin (mfFanout H i - 1)) where
  toFun
    | .orig f => Sum.inl f
    | .copy i r => Sum.inr ⟨i, r⟩
  invFun
    | Sum.inl f => .orig f
    | Sum.inr ⟨i, r⟩ => .copy i r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with f | ⟨i, r⟩ <;> rfl

private def mfEdgeEquiv :
    MFEdge H ≃ Fin H.nVar ⊕
      ((Σ i : Fin H.nVar, Fin (mfFanout H i - 2)) ⊕
       (Σ i : Fin H.nVar, { _hk : PLift (2 ≤ mfFanout H i) // True } × Fin (mfFanout H i))) where
  toFun
    | .root i => Sum.inl i
    | .chain i r => Sum.inr (Sum.inl ⟨i, r⟩)
    | .leaf i r hk => Sum.inr (Sum.inr ⟨i, ⟨⟨⟨hk⟩, trivial⟩, r⟩⟩)
  invFun
    | Sum.inl i => .root i
    | Sum.inr (Sum.inl ⟨i, r⟩) => .chain i r
    | Sum.inr (Sum.inr ⟨i, ⟨⟨⟨hk⟩, _⟩, r⟩⟩) => .leaf i r hk
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (⟨i, r⟩ | ⟨i, ⟨⟨⟨hk⟩, _⟩, r⟩⟩) <;> rfl

private instance : Fintype (MFVert H) := Fintype.ofEquiv _ (mfVertEquiv H).symm
private instance : Fintype (MFEdge H) := Fintype.ofEquiv _ (mfEdgeEquiv H).symm

private def mfVertDeg : MFVert H → ℕ
  | .orig f => H.deg f
  | .copy _ _ => 3

private lemma mfVertDeg_le (u : MFVert H) : mfVertDeg H u ≤ 3 := by
  cases u with
  | orig f => exact H.deg_le f
  | copy _ _ => exact le_rfl

private def mfSrc : MFEdge H → MFVert H
  | .root i =>
      if hk : 2 ≤ mfFanout H i then
        .copy i ⟨0, by omega⟩
      else if h1 : mfFanout H i = 1 then
        .orig ((mfRefEquiv H i).symm ⟨0, by omega⟩).1.1
      else
        .orig ⟨0, H.hnFac⟩
  | .chain i r => .copy i ⟨r.1, by have := r.2; omega⟩
  | .leaf i r hk =>
      if hlt : r.1 < mfFanout H i - 1 then
        .copy i ⟨r.1, hlt⟩
      else
        .copy i ⟨mfFanout H i - 2, by omega⟩

private def mfDst : MFEdge H → MFVert H
  | .root i =>
      if hk : 2 ≤ mfFanout H i then
        .copy i ⟨0, by omega⟩
      else if h1 : mfFanout H i = 1 then
        .orig ((mfRefEquiv H i).symm ⟨0, by omega⟩).1.1
      else
        .orig ⟨0, H.hnFac⟩
  | .chain i r => .copy i ⟨r.1 + 1, by have := r.2; omega⟩
  | .leaf i r _ => .orig ((mfRefEquiv H i).symm r).1.1

private def mfShift : MFEdge H → (Fin mu → Bool)
  | .root i =>
      if _hk : 2 ≤ mfFanout H i then
        fun _ => false
      else if h1 : mfFanout H i = 1 then
        let pr := (mfRefEquiv H i).symm ⟨0, by omega⟩
        H.portShift pr.1.1 pr.1.2
      else
        fun _ => false
  | .chain _ _ => fun _ => false
  | .leaf i r _ =>
      let pr := (mfRefEquiv H i).symm r
      H.portShift pr.1.1 pr.1.2

private def mfLocalPort : (u : MFVert H) → Fin (mfVertDeg H u) → MFEdge H × Bool
  | .orig f, p =>
      let i := H.portVar f p
      if hk : 2 ≤ mfFanout H i then
        (.leaf i (mfRefEquiv H i ⟨⟨f, p⟩, rfl⟩) hk, true)
      else
        (.root i, true)
  | .copy i r, p =>
      have hk : 2 ≤ mfFanout H i := by have := r.2; omega
      if p.1 = 0 then
        if _h0 : r.1 = 0 then (.root i, false)
        else (.chain i ⟨r.1 - 1, by have := r.2; omega⟩, true)
      else if p.1 = 1 then
        (.leaf i ⟨r.1, by have := r.2; omega⟩ hk, false)
      else
        if _hlast : r.1 + 1 < mfFanout H i - 1 then
          (.chain i ⟨r.1, by have := r.2; omega⟩, false)
        else
          (.leaf i ⟨mfFanout H i - 1, by omega⟩ hk, false)

private lemma mfShift_mem (e : MFEdge H) :
    mfShift H e = (fun _ => false) ∨ ∃ f p, mfShift H e = H.portShift f p := by
  cases e with
  | root i =>
      simp only [mfShift]
      split_ifs with hk h1
      · exact Or.inl rfl
      · let pr := (mfRefEquiv H i).symm ⟨0, by omega⟩
        exact Or.inr ⟨pr.1.1, pr.1.2, rfl⟩
      · exact Or.inl rfl
  | chain _ _ => exact Or.inl rfl
  | leaf i r _ =>
      let pr := (mfRefEquiv H i).symm r
      exact Or.inr ⟨pr.1.1, pr.1.2, rfl⟩

private lemma mfLocalPort_valid (u : MFVert H) (p : Fin (mfVertDeg H u)) :
    ((mfLocalPort H u p).2 = false → mfSrc H (mfLocalPort H u p).1 = u) ∧
    ((mfLocalPort H u p).2 = true → mfDst H (mfLocalPort H u p).1 = u) := by
  cases u with
  | orig f =>
      simp only [mfLocalPort]
      split_ifs with hk
      · refine ⟨False.elim, fun _ => ?_⟩
        simp only [mfDst, Equiv.symm_apply_apply]
      · refine ⟨False.elim, fun _ => ?_⟩
        have hpos : 0 < mfFanout H (H.portVar f p) :=
          Fintype.card_pos_iff.mpr ⟨⟨⟨f, p⟩, rfl⟩⟩
        have h1 : mfFanout H (H.portVar f p) = 1 := by omega
        simp only [mfDst, hk, ↓reduceDIte]
        rw [dif_pos h1]
        have heq : (mfRefEquiv H (H.portVar f p)).symm ⟨0, by omega⟩ = ⟨⟨f, p⟩, rfl⟩ := by
          apply (mfRefEquiv H (H.portVar f p)).injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by have := (mfRefEquiv H (H.portVar f p) ⟨⟨f, p⟩, rfl⟩).2; omega)
        rw [heq]
  | copy i r =>
      have hk : 2 ≤ mfFanout H i := by have := r.2; omega
      simp only [mfLocalPort]
      split_ifs with hp0 hr0 hp1 hlast
      · refine ⟨fun _ => ?_, False.elim⟩
        simp only [mfSrc, hk, ↓reduceDIte]
        congr 1; exact Fin.ext hr0.symm
      · refine ⟨False.elim, fun _ => ?_⟩
        simp only [mfDst]
        congr 1; exact Fin.ext (by dsimp; omega)
      · refine ⟨fun _ => ?_, False.elim⟩
        have hlt : r.1 < mfFanout H i - 1 := r.2
        simp only [mfSrc, hlt, ↓reduceDIte]
      · refine ⟨fun _ => ?_, False.elim⟩
        simp only [mfSrc]
      · refine ⟨fun _ => ?_, False.elim⟩
        have hnot : ¬ (mfFanout H i - 1 < mfFanout H i - 1) := lt_irrefl _
        simp only [mfSrc, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by have := r.2; dsimp; omega)

private lemma mfCopySigma_eq (i : Fin H.nVar) {r₁ r₂ : Fin (mfFanout H i - 1)}
    {p₁ : Fin (mfVertDeg H (.copy i r₁))} {p₂ : Fin (mfVertDeg H (.copy i r₂))}
    (hr : r₁.1 = r₂.1) (hp : p₁.1 = p₂.1) :
    (⟨.copy i r₁, p₁⟩ : Σ u : MFVert H, Fin (mfVertDeg H u)) = ⟨.copy i r₂, p₂⟩ := by
  have hr' : r₁ = r₂ := Fin.ext hr
  subst hr'
  exact congrArg (Sigma.mk _) (Fin.ext hp)

private def mfPortInv : MFEdge H × Bool → Option (Σ u : MFVert H, Fin (mfVertDeg H u))
  | (.root i, false) =>
      if hk : 2 ≤ mfFanout H i then some ⟨.copy i ⟨0, by omega⟩, (0 : Fin 3)⟩ else none
  | (.root i, true) =>
      if h1 : mfFanout H i = 1 then
        let pr := (mfRefEquiv H i).symm ⟨0, by omega⟩
        some ⟨.orig pr.1.1, pr.1.2⟩
      else none
  | (.chain i r, false) =>
      some ⟨.copy i ⟨r.1, by have := r.2; omega⟩, (2 : Fin 3)⟩
  | (.chain i r, true) =>
      some ⟨.copy i ⟨r.1 + 1, by have := r.2; omega⟩, (0 : Fin 3)⟩
  | (.leaf i r hk, false) =>
      if hlt : r.1 < mfFanout H i - 1 then
        some ⟨.copy i ⟨r.1, hlt⟩, (1 : Fin 3)⟩
      else
        some ⟨.copy i ⟨mfFanout H i - 2, by omega⟩, (2 : Fin 3)⟩
  | (.leaf i r _, true) =>
      let pr := (mfRefEquiv H i).symm r
      some ⟨.orig pr.1.1, pr.1.2⟩

private lemma mfPortInv_localPort (up : Σ u : MFVert H, Fin (mfVertDeg H u)) :
    mfPortInv H (mfLocalPort H up.1 up.2) = some up := by
  rcases up with ⟨u, p⟩
  cases u with
  | orig f =>
      simp only [mfLocalPort]
      split_ifs with hk
      · dsimp only [mfPortInv]
        rw [Equiv.symm_apply_apply]
      · have hpos : 0 < mfFanout H (H.portVar f p) :=
          Fintype.card_pos_iff.mpr ⟨⟨⟨f, p⟩, rfl⟩⟩
        have h1 : mfFanout H (H.portVar f p) = 1 := by omega
        simp only [mfPortInv, h1, ↓reduceDIte]
        have heq : (mfRefEquiv H (H.portVar f p)).symm ⟨0, by omega⟩ = ⟨⟨f, p⟩, rfl⟩ := by
          apply (mfRefEquiv H (H.portVar f p)).injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by have := (mfRefEquiv H (H.portVar f p) ⟨⟨f, p⟩, rfl⟩).2; omega)
        rw [heq]
  | copy i r =>
      have hk : 2 ≤ mfFanout H i := by have := r.2; omega
      simp only [mfLocalPort]
      split_ifs with hp0 hr0 hp1 hlast
      · simp only [mfPortInv, hk, ↓reduceDIte]
        exact congrArg some (mfCopySigma_eq H i hr0.symm hp0.symm)
      · simp only [mfPortInv]
        exact congrArg some (mfCopySigma_eq H i (by dsimp; omega) hp0.symm)
      · have hlt : r.1 < mfFanout H i - 1 := r.2
        simp only [mfPortInv, hlt, ↓reduceDIte]
        exact congrArg some (mfCopySigma_eq H i rfl hp1.symm)
      · simp only [mfPortInv]
        have hp2 : p.1 = 2 := by have := p.2; simp [mfVertDeg] at this; omega
        exact congrArg some (mfCopySigma_eq H i rfl hp2.symm)
      · have hnot : ¬ (mfFanout H i - 1 < mfFanout H i - 1) := lt_irrefl _
        simp only [mfPortInv, hnot, ↓reduceDIte]
        have hr2 : mfFanout H i - 2 = r.1 := by have := r.2; omega
        have hp2 : p.1 = 2 := by have := p.2; simp [mfVertDeg] at this; omega
        exact congrArg some (mfCopySigma_eq H i hr2 hp2.symm)

private lemma mfLocalPort_inj :
    Function.Injective (fun up : Σ u : MFVert H, Fin (mfVertDeg H u) =>
      mfLocalPort H up.1 up.2) := by
  intro up₁ up₂ h
  have h1 := congrArg (mfPortInv H) h
  rw [mfPortInv_localPort, mfPortInv_localPort] at h1
  exact Option.some.inj h1

private lemma mfSumFanout_le : ∑ i : Fin H.nVar, mfFanout H i ≤ 3 * H.nFac := by
  have hcard : ∑ i : Fin H.nVar, mfFanout H i = Fintype.card (MFPort H) := by
    have e : (Σ i : Fin H.nVar, MFRefs H i) ≃ MFPort H :=
      { toFun := fun x => x.2.1
        invFun := fun p => ⟨H.portVar p.1 p.2, ⟨p, rfl⟩⟩
        left_inv := fun ⟨i, ⟨p, hp⟩⟩ => by subst hp; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    rfl
  rw [hcard, Fintype.card_sigma]
  calc
    ∑ f : Fin H.nFac, Fintype.card (Fin (H.deg f))
        = ∑ f : Fin H.nFac, H.deg f := by simp
    _ ≤ ∑ _f : Fin H.nFac, 3 := Finset.sum_le_sum (fun f _ => H.deg_le f)
    _ = 3 * H.nFac := by simp [mul_comm]

private lemma mfVert_card_le : Fintype.card (MFVert H) ≤ 4 * H.nFac := by
  rw [Fintype.card_congr (mfVertEquiv H), Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have h1 : ∑ i : Fin H.nVar, Fintype.card (Fin (mfFanout H i - 1)) ≤
      ∑ i : Fin H.nVar, mfFanout H i := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Fintype.card_fin]
    omega
  have h2 := mfSumFanout_le H
  omega

private lemma mfEdge_card_le : Fintype.card (MFEdge H) ≤ H.nVar + 6 * H.nFac := by
  rw [Fintype.card_congr (mfEdgeEquiv H), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma, Fintype.card_sigma]
  have h1 : ∑ i : Fin H.nVar, Fintype.card (Fin (mfFanout H i - 2)) ≤
      ∑ i : Fin H.nVar, mfFanout H i := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Fintype.card_fin]
    omega
  have h2 : ∑ i : Fin H.nVar,
      Fintype.card ({ _hk : PLift (2 ≤ mfFanout H i) // True } × Fin (mfFanout H i)) ≤
      ∑ i : Fin H.nVar, mfFanout H i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    by_cases hk : 2 ≤ mfFanout H i
    · have : Fintype.card { _hk : PLift (2 ≤ mfFanout H i) // True } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨hk⟩, trivial⟩, fun ⟨⟨_⟩, _⟩ => rfl⟩
      rw [this, one_mul]
    · have : IsEmpty { _hk : PLift (2 ≤ mfFanout H i) // True } :=
        ⟨fun ⟨⟨h⟩, _⟩ => hk h⟩
      rw [Fintype.card_eq_zero, zero_mul]
      exact Nat.zero_le _
  have h3 := mfSumFanout_le H
  omega

private inductive MFAuxEdge : Type
  | chain (i : Fin H.nVar) (r : Fin (mfFanout H i - 2))
  | leaf (i : Fin H.nVar) (r : Fin (mfFanout H i)) (hk : 2 ≤ mfFanout H i)

private def mfAuxEdgeEquiv :
    MFAuxEdge H ≃ (Σ i : Fin H.nVar, Fin (mfFanout H i - 2)) ⊕
      (Σ i : Fin H.nVar, { _hk : PLift (2 ≤ mfFanout H i) // True } × Fin (mfFanout H i)) where
  toFun
    | .chain i r => Sum.inl ⟨i, r⟩
    | .leaf i r hk => Sum.inr ⟨i, ⟨⟨⟨hk⟩, trivial⟩, r⟩⟩
  invFun
    | Sum.inl ⟨i, r⟩ => .chain i r
    | Sum.inr ⟨i, ⟨⟨⟨hk⟩, _⟩, r⟩⟩ => .leaf i r hk
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, r⟩ | ⟨i, ⟨⟨⟨hk⟩, _⟩, r⟩⟩ <;> rfl

private instance : Fintype (MFAuxEdge H) := Fintype.ofEquiv _ (mfAuxEdgeEquiv H).symm

private def mfAssignOf (y : Fin H.nVar → (Fin mu → Bool) → Bool)
    (aux : MFAuxEdge H → (Fin mu → Bool) → Bool) : MFEdge H → (Fin mu → Bool) → Bool
  | .root i => y i
  | .chain i r => aux (.chain i r)
  | .leaf i r hk => aux (.leaf i r hk)

private def mfAuxConst (y : Fin H.nVar → (Fin mu → Bool) → Bool) :
    MFAuxEdge H → (Fin mu → Bool) → Bool
  | .chain i _ => y i
  | .leaf i _ _ => y i

private def mfRead (assign : MFEdge H → (Fin mu → Bool) → Bool)
    (u : MFVert H) (x : Fin mu → Bool) (p : Fin (mfVertDeg H u)) : Bool :=
  let info := mfLocalPort H u p
  let bx : Fin mu → Bool :=
    if info.2 then fun k => xor (x k) (mfShift H info.1 k) else x
  assign info.1 bx

private lemma mfCopyRead0 (y : Fin H.nVar → (Fin mu → Bool) → Bool)
    (aux : MFAuxEdge H → (Fin mu → Bool) → Bool)
    (i : Fin H.nVar) (r : Fin (mfFanout H i - 1)) (x : Fin mu → Bool) :
    mfRead H (mfAssignOf H y aux) (.copy i r) x (0 : Fin 3) =
    if _h0 : r.1 = 0 then y i x
    else aux (.chain i ⟨r.1 - 1, by have := r.2; omega⟩) x := by
  by_cases h0 : r.1 = 0
  · simp [mfRead, mfLocalPort, h0, mfAssignOf]
  · simp [mfRead, mfLocalPort, h0, mfShift, mfAssignOf]

private lemma mfCopyRead1 (y : Fin H.nVar → (Fin mu → Bool) → Bool)
    (aux : MFAuxEdge H → (Fin mu → Bool) → Bool)
    (i : Fin H.nVar) (r : Fin (mfFanout H i - 1)) (x : Fin mu → Bool) :
    mfRead H (mfAssignOf H y aux) (.copy i r) x (1 : Fin 3) =
    aux (.leaf i ⟨r.1, by have := r.2; omega⟩ (by have := r.2; omega)) x := by
  simp [mfRead, mfLocalPort, mfAssignOf]

private lemma mfCopyRead2 (y : Fin H.nVar → (Fin mu → Bool) → Bool)
    (aux : MFAuxEdge H → (Fin mu → Bool) → Bool)
    (i : Fin H.nVar) (r : Fin (mfFanout H i - 1)) (x : Fin mu → Bool) :
    mfRead H (mfAssignOf H y aux) (.copy i r) x (2 : Fin 3) =
    if _hlast : r.1 + 1 < mfFanout H i - 1 then
      aux (.chain i ⟨r.1, by have := r.2; omega⟩) x
    else
      aux (.leaf i ⟨mfFanout H i - 1, by have := r.2; omega⟩ (by have := r.2; omega)) x := by
  by_cases hlast : r.1 + 1 < mfFanout H i - 1
  · simp [mfRead, mfLocalPort, hlast, mfAssignOf]
  · simp [mfRead, mfLocalPort, hlast, mfAssignOf]

private lemma mfCopyProd_eq {K : Type} [Field K]
    (y : Fin H.nVar → (Fin mu → Bool) → Bool)
    (aux : MFAuxEdge H → (Fin mu → Bool) → Bool) :
    (∏ i : Fin H.nVar, ∏ r : Fin (mfFanout H i - 1), ∏ x : Fin mu → Bool,
      delta3 K (mfRead H (mfAssignOf H y aux) (.copy i r) x)) =
    if aux = mfAuxConst H y then (1 : K) else 0 := by
  by_cases haux : aux = mfAuxConst H y
  · subst haux
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun x _ => ?_
    apply delta3_eq_one_of_eq
    · rw [mfCopyRead0, mfCopyRead1]; split_ifs <;> rfl
    · rw [mfCopyRead1, mfCopyRead2]; split_ifs <;> rfl
  · rw [if_neg haux]
    by_contra hne
    apply haux
    have hall : ∀ (i : Fin H.nVar) (r : Fin (mfFanout H i - 1)) (x : Fin mu → Bool),
        mfRead H (mfAssignOf H y aux) (.copy i r) x (0 : Fin 3) =
        mfRead H (mfAssignOf H y aux) (.copy i r) x (1 : Fin 3) ∧
        mfRead H (mfAssignOf H y aux) (.copy i r) x (1 : Fin 3) =
        mfRead H (mfAssignOf H y aux) (.copy i r) x (2 : Fin 3) := by
      intro i r x
      exact delta3_ne_zero (K := K) fun h0 =>
        hne (Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_univ r)
            (Finset.prod_eq_zero (Finset.mem_univ x) h0)))
    have hchain : ∀ (i : Fin H.nVar) (x : Fin mu → Bool) (m : ℕ) (hm : m < mfFanout H i - 2),
        aux (.chain i ⟨m, hm⟩) x = y i x := by
      intro i x m
      induction m with
      | zero =>
          intro hm
          have ⟨h01, h12⟩ := hall i ⟨0, by omega⟩ x
          rw [mfCopyRead0, mfCopyRead1] at h01
          rw [mfCopyRead1, mfCopyRead2] at h12
          simp only [↓reduceDIte] at h01
          have hlt : 0 + 1 < mfFanout H i - 1 := by omega
          simp only [hlt, ↓reduceDIte] at h12
          rw [← h12, ← h01]
      | succ m ih =>
          intro hm
          have hm' : m < mfFanout H i - 2 := by omega
          have hprev := ih hm'
          have ⟨h01, h12⟩ := hall i ⟨m + 1, by omega⟩ x
          rw [mfCopyRead0, mfCopyRead1] at h01
          rw [mfCopyRead1, mfCopyRead2] at h12
          have hne0 : ¬ (m + 1 = 0) := by omega
          have hlt : m + 1 + 1 < mfFanout H i - 1 := by omega
          simp only [hne0, ↓reduceDIte] at h01
          simp only [hlt, ↓reduceDIte] at h12
          rw [← h12, ← h01]; exact hprev
    funext e x
    cases e with
    | chain i r => exact hchain i x r.1 r.2
    | leaf i r hk =>
        by_cases hlt : r.1 < mfFanout H i - 1
        · have ⟨h01, _⟩ := hall i ⟨r.1, hlt⟩ x
          rw [mfCopyRead0, mfCopyRead1] at h01
          have h0 : (if _h0 : r.1 = 0 then y i x
              else aux (.chain i ⟨r.1 - 1, by omega⟩) x) = y i x := by
            split_ifs with h0
            · rfl
            · exact hchain i x (r.1 - 1) (by omega)
          rw [h0] at h01
          exact h01.symm
        · have hrval : r = ⟨mfFanout H i - 1, by omega⟩ :=
            Fin.ext (by have := r.2; dsimp; omega)
          have ⟨h01, h12⟩ := hall i ⟨mfFanout H i - 2, by omega⟩ x
          rw [mfCopyRead0, mfCopyRead1] at h01
          rw [mfCopyRead1, mfCopyRead2] at h12
          have h0 : (if _h0 : mfFanout H i - 2 = 0 then y i x
              else aux (.chain i ⟨mfFanout H i - 2 - 1, by omega⟩) x) = y i x := by
            split_ifs with h0
            · rfl
            · exact hchain i x (mfFanout H i - 2 - 1) (by omega)
          have hnotlast : ¬ (mfFanout H i - 2 + 1 < mfFanout H i - 1) := by omega
          rw [h0] at h01
          simp only [hnotlast, ↓reduceDIte] at h12
          rw [hrval, ← h12, ← h01]; rfl

private def mfTable {K : Type} [Field K]
    (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K) :
    (u : MFVert H) → (Fin mu → Bool) → (Fin (mfVertDeg H u) → Bool) → K
  | .orig f, x, a => tab f x a
  | .copy _ _, _, a => delta3 K a

private lemma mfRawEval_eq {K : Type} [Field K]
    (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K) :
    (∑ assign : MFEdge H → (Fin mu → Bool) → Bool,
      ∏ u : MFVert H, ∏ x : Fin mu → Bool,
        mfTable H tab u x (mfRead H assign u x)) = H.eval tab := by
  let eAssign : ((Fin H.nVar → (Fin mu → Bool) → Bool) ×
      (MFAuxEdge H → (Fin mu → Bool) → Bool)) ≃ (MFEdge H → (Fin mu → Bool) → Bool) :=
    { toFun := fun p => mfAssignOf H p.1 p.2
      invFun := fun a => (fun i => a (.root i), fun e =>
        match e with
        | .chain i r => a (.chain i r)
        | .leaf i r hk => a (.leaf i r hk))
      left_inv := fun ⟨y, aux⟩ => by
        ext1
        · funext i x; rfl
        · funext e x; cases e <;> rfl
      right_inv := fun a => by
        funext e x; cases e <;> rfl }
  rw [← Equiv.sum_comp eAssign, Fintype.sum_prod_type]
  unfold MaskedFactorHost.eval
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : ∀ aux, eAssign (y, aux) = mfAssignOf H y aux := fun _ => rfl
  have hsplit : ∀ aux : MFAuxEdge H → (Fin mu → Bool) → Bool,
      (∏ u : MFVert H, ∏ x : Fin mu → Bool,
        mfTable H tab u x (mfRead H (mfAssignOf H y aux) u x)) =
      (∏ f : Fin H.nFac, ∏ x : Fin mu → Bool,
        tab f x (mfRead H (mfAssignOf H y aux) (.orig f) x)) *
      (∏ i : Fin H.nVar, ∏ r : Fin (mfFanout H i - 1), ∏ x : Fin mu → Bool,
        delta3 K (mfRead H (mfAssignOf H y aux) (.copy i r) x)) := by
    intro aux
    rw [← Equiv.prod_comp (mfVertEquiv H).symm, Fintype.prod_sum_type, Fintype.prod_sigma]
    rfl
  simp_rw [he, hsplit, mfCopyProd_eq]
  rw [Finset.sum_eq_single (mfAuxConst H y)]
  · rw [if_pos rfl, mul_one]
    refine Finset.prod_congr rfl fun f _ => Finset.prod_congr rfl fun x _ => congrArg (tab f x) ?_
    funext p
    by_cases hk : 2 ≤ mfFanout H (H.portVar f p)
    · simp only [mfRead, mfLocalPort, hk, ↓reduceDIte, ↓reduceIte, mfShift, mfAssignOf, mfAuxConst]
      rw [Equiv.symm_apply_apply]
    · have hpos : 0 < mfFanout H (H.portVar f p) :=
        Fintype.card_pos_iff.mpr ⟨⟨⟨f, p⟩, rfl⟩⟩
      have h1 : mfFanout H (H.portVar f p) = 1 := by omega
      have heq : (mfRefEquiv H (H.portVar f p)).symm ⟨0, by omega⟩ = ⟨⟨f, p⟩, rfl⟩ := by
        apply (mfRefEquiv H (H.portVar f p)).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (by have := (mfRefEquiv H (H.portVar f p) ⟨⟨f, p⟩, rfl⟩).2; omega)
      simp only [mfRead, mfLocalPort, hk, ↓reduceDIte, ↓reduceIte, mfAssignOf, mfShift]
      rw [dif_pos h1, heq]
  · intro aux _ hne
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Compile a `MaskedFactorHost` into a `D`-independent `MaskedNet` host graph with
injective single-bit port incidence, degree ≤ 3, exact mask preservation, and exact value. -/
theorem MaskedFactorHost.compile :
    ∃ (numPos numEdges : ℕ)
      (src dst : Fin numEdges → Fin numPos)
      (shift : Fin numEdges → (Fin mu → Bool))
      (localDeg : Fin numPos → ℕ)
      (localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ _e : Fin numEdges, Fin 1 × Bool)
      (localPort_valid : ∀ v p',
        let info := localPort v p'
        (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
      (tableMap : ∀ {K : Type} [Field K],
        (∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K) →
        ∀ v : Fin numPos, (Fin mu → Bool) → (Fin (localDeg v) → Bool) → K)
      (vertKind : Fin numPos → Option (Fin H.nFac)),
      numPos ≤ 4 * H.nFac ∧
      numEdges ≤ H.nVar + 6 * H.nFac ∧
      (∀ v : Fin numPos, localDeg v ≤ 3) ∧
      (Function.Injective (fun vp : Σ v : Fin numPos, Fin (localDeg v) =>
        localPort vp.1 vp.2)) ∧
      (∀ e : Fin numEdges,
        shift e = (fun _ => false) ∨ ∃ f p, shift e = H.portShift f p) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K),
        (∀ f x a, tab f x a = 0 ∨ tab f x a = 1) →
        ∀ v x a, tableMap tab v x a = 0 ∨ tableMap tab v x a = 1) ∧
      (∀ {K : Type} [Field K]
        (tab₁ tab₂ : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K)
        (x : Fin mu → Bool),
        (∀ f, tab₁ f x = tab₂ f x) →
        ∀ v, tableMap tab₁ v x = tableMap tab₂ v x) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K)
        (v : Fin numPos) (x : Fin mu → Bool) (a : Fin 3 → Bool) (hv : localDeg v ≤ 3),
        tableMap tab v x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hv⟩) =
          match vertKind v with
          | some f => tab f x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 (H.deg_le f)⟩)
          | none => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K),
        ({ mu := mu
           numPos := numPos
           numEdges := numEdges
           src := src
           dst := dst
           shift := shift
           width := fun _ => 1
           localDeg := localDeg
           localPort := localPort
           localPort_valid := localPort_valid
           table := tableMap tab } : MaskedNet K).value = H.eval tab) := by
  let eV : MFVert H ≃ Fin (Fintype.card (MFVert H)) := Fintype.equivFin (MFVert H)
  let eE : MFEdge H ≃ Fin (Fintype.card (MFEdge H)) := Fintype.equivFin (MFEdge H)
  refine ⟨Fintype.card (MFVert H), Fintype.card (MFEdge H),
    fun e => eV (mfSrc H (eE.symm e)),
    fun e => eV (mfDst H (eE.symm e)),
    fun e => mfShift H (eE.symm e),
    fun v => mfVertDeg H (eV.symm v),
    fun v p =>
      let info := mfLocalPort H (eV.symm v) p
      ⟨eE info.1, (0, info.2)⟩,
    fun v p => by
      have hv := mfLocalPort_valid H (eV.symm v) p
      dsimp only
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [eE.symm_apply_apply, hv.1 h, eV.apply_symm_apply]
      · rw [eE.symm_apply_apply, hv.2 h, eV.apply_symm_apply],
    fun {K} _ tab v x a => mfTable H tab (eV.symm v) x a,
    fun v => match eV.symm v with | .orig f => some f | .copy _ _ => none,
    mfVert_card_le H, mfEdge_card_le H,
    fun v => mfVertDeg_le H (eV.symm v),
    ?_,
    fun e => mfShift_mem H (eE.symm e),
    ?_, ?_, ?_, ?_⟩
  · intro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
    dsimp only at h
    have h1 : eE (mfLocalPort H (eV.symm v₁) p₁).1 = eE (mfLocalPort H (eV.symm v₂) p₂).1 :=
      congrArg Sigma.fst h
    have h2 : (mfLocalPort H (eV.symm v₁) p₁).2 = (mfLocalPort H (eV.symm v₂) p₂).2 :=
      congrArg (fun s : Σ _e : Fin (Fintype.card (MFEdge H)), Fin 1 × Bool => s.2.2) h
    have heq : mfLocalPort H (eV.symm v₁) p₁ = mfLocalPort H (eV.symm v₂) p₂ :=
      Prod.ext (eE.injective h1) h2
    have hup : (⟨eV.symm v₁, p₁⟩ : Σ u : MFVert H, Fin (mfVertDeg H u)) = ⟨eV.symm v₂, p₂⟩ :=
      mfLocalPort_inj H heq
    have hv : v₁ = v₂ := eV.symm.injective (congrArg Sigma.fst hup)
    subst hv
    have hp : p₁ = p₂ := by cases hup; rfl
    subst hp; rfl
  · intro K _ tab h01 v x a
    dsimp only at a ⊢
    generalize eV.symm v = u at a ⊢
    cases u with
    | orig f => exact h01 f x a
    | copy i r =>
        dsimp only [mfTable, delta3]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
  · intro K _ tab₁ tab₂ x heq v
    dsimp only
    generalize eV.symm v = u
    cases u with
    | orig f => exact heq f
    | copy i r => rfl
  · intro K _ tab v x a hv
    have hfn : ∀ (u : MFVert H) (hu : mfVertDeg H u ≤ 3),
        mfTable H tab u x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hu⟩) =
          match (match u with | .orig f => some f | .copy _ _ => none) with
          | some f => tab f x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 (H.deg_le f)⟩)
          | none => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0 :=
      fun u hu => by cases u <;> rfl
    exact hfn (eV.symm v) hv
  · intro K _ tab
    unfold MaskedNet.value
    let eA : (MFEdge H → (Fin mu → Bool) → Bool) ≃
        ((e : Fin (Fintype.card (MFEdge H))) → (Fin mu → Bool) → Fin 1 → Bool) :=
      { toFun := fun a e x _ => a (eE.symm e) x
        invFun := fun a e x => a (eE e) x 0
        left_inv := fun a => by funext e x; simp
        right_inv := fun a => by funext e x b; fin_cases b; simp }
    rw [← Equiv.sum_comp eA, ← mfRawEval_eq H tab]
    refine Finset.sum_congr rfl fun assign _ => ?_
    rw [← Equiv.prod_comp eV]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun x _ => ?_
    have h1 : eV.symm (eV u) = u := eV.symm_apply_apply u
    have htab : ∀ (u' : MFVert H), u' = u →
        mfTable H tab u' x (fun p =>
          eA assign (eE (mfLocalPort H u' p).1)
            (if (mfLocalPort H u' p).2 then fun k => xor (x k) (mfShift H (eE.symm (eE (mfLocalPort H u' p).1)) k)
             else x) 0) =
        mfTable H tab u x (mfRead H assign u x) := by
      rintro u' rfl
      congr 1; funext p
      simp only [eA, Equiv.coe_fn_mk, Equiv.symm_apply_apply, mfRead]
    exact htab (eV.symm (eV u)) h1

end MaskedFactorCompile


/-! ### Fan-in-2 Boolean circuit structure matching `Fin.foldl` -/

/-- Exact `Fin.foldl` evaluation of a fan-in-2 Boolean circuit (wire `ℓ` is constant `false`). -/
def circEvalFoldl {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) : Fin (ℓ + 1 + g) → Bool :=
  Fin.foldl g
    (fun wv i =>
      Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
        (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                  (wv ⟨in2 i, by have := hin2 i; omega⟩)))
    (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false)

private lemma circEvalFoldl_prefix {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) (k : ℕ) (hk : k ≤ g) :
    let step : (Fin (ℓ + 1 + g) → Bool) → Fin g → (Fin (ℓ + 1 + g) → Bool) := fun wv i =>
      Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
        (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                  (wv ⟨in2 i, by have := hin2 i; omega⟩))
    let init : Fin (ℓ + 1 + g) → Bool := fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false
    let w_k := Fin.foldl k (fun wv (i : Fin k) => step wv ⟨i.1, by omega⟩) init
    (∀ j : Fin (ℓ + 1 + g), ∀ hj : j.1 < ℓ, w_k j = x ⟨j.1, hj⟩) ∧
    w_k ⟨ℓ, by omega⟩ = false ∧
    (∀ i : Fin g, i.1 < k →
      w_k ⟨ℓ + 1 + i.1, by omega⟩ =
        gateFn i (w_k ⟨in1 i, by have := hin1 i; omega⟩)
                 (w_k ⟨in2 i, by have := hin2 i; omega⟩)) := by
  induction k with
  | zero =>
      dsimp only
      refine ⟨fun j hj => by simp [Fin.foldl_zero, hj], by simp [Fin.foldl_zero],
        fun i hi => by omega⟩
  | succ k ih =>
      intro step init
      have hkle : k ≤ g := by omega
      rcases ih hkle with ⟨h_in, h_fls, h_gt⟩
      set w_prev := Fin.foldl k (fun wv (i : Fin k) => step wv ⟨i.1, by omega⟩) init
      have hfold : Fin.foldl (k + 1) (fun wv (i : Fin (k + 1)) => step wv ⟨i.1, by omega⟩) init =
          step w_prev ⟨k, by omega⟩ := by
        rw [Fin.foldl_succ_last]
        rfl
      rw [hfold]
      have hne_upd : ∀ j : Fin (ℓ + 1 + g), j.1 < ℓ + 1 + k →
          step w_prev ⟨k, by omega⟩ j = w_prev j := by
        intro j hj
        dsimp only [step]
        rw [Function.update_of_ne]
        intro h
        have := congrArg Fin.val h
        dsimp at this; omega
      refine ⟨fun j hj => ?_, ?_, fun i hi => ?_⟩
      · rw [hne_upd j (by omega), h_in j hj]
      · rw [hne_upd ⟨ℓ, by omega⟩ (by dsimp; omega), h_fls]
      · by_cases hik : i.1 < k
        · rw [hne_upd ⟨ℓ + 1 + i.1, by omega⟩ (by dsimp; omega),
            hne_upd ⟨in1 i, by have := hin1 i; omega⟩ (by have := hin1 i; dsimp; omega),
            hne_upd ⟨in2 i, by have := hin2 i; omega⟩ (by have := hin2 i; dsimp; omega)]
          exact h_gt i hik
        · have hik_eq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hik_eq]
          have h1 := hne_upd ⟨in1 ⟨k, by omega⟩, by have := hin1 ⟨k, by omega⟩; omega⟩
            (by have := hin1 ⟨k, by omega⟩; dsimp at this ⊢; omega)
          have h2 := hne_upd ⟨in2 ⟨k, by omega⟩, by have := hin2 ⟨k, by omega⟩; omega⟩
            (by have := hin2 ⟨k, by omega⟩; dsimp at this ⊢; omega)
          rw [h1, h2]
          dsimp only [step]
          rw [Function.update_self]

lemma circEvalFoldl_input {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) (j : Fin (ℓ + 1 + g)) (hj : j.1 < ℓ) :
    circEvalFoldl in1 in2 hin1 hin2 gateFn x j = x ⟨j.1, hj⟩ :=
  (circEvalFoldl_prefix in1 in2 hin1 hin2 gateFn x g le_rfl).1 j hj

lemma circEvalFoldl_false {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) :
    circEvalFoldl in1 in2 hin1 hin2 gateFn x ⟨ℓ, by omega⟩ = false :=
  (circEvalFoldl_prefix in1 in2 hin1 hin2 gateFn x g le_rfl).2.1

lemma circEvalFoldl_gate {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) (i : Fin g) :
    circEvalFoldl in1 in2 hin1 hin2 gateFn x ⟨ℓ + 1 + i.1, by omega⟩ =
      gateFn i (circEvalFoldl in1 in2 hin1 hin2 gateFn x ⟨in1 i, by have := hin1 i; omega⟩)
               (circEvalFoldl in1 in2 hin1 hin2 gateFn x ⟨in2 i, by have := hin2 i; omega⟩) :=
  (circEvalFoldl_prefix in1 in2 hin1 hin2 gateFn x g le_rfl).2.2 i i.2

lemma circEvalFoldl_unique {ℓ g : ℕ}
    (in1 in2 : Fin g → ℕ)
    (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
    (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
    (gateFn : Fin g → Bool → Bool → Bool)
    (x : Fin ℓ → Bool) (w : Fin (ℓ + 1 + g) → Bool)
    (h_in : ∀ j : Fin ℓ, w ⟨j.1, by omega⟩ = x j)
    (h_fls : w ⟨ℓ, by omega⟩ = false)
    (h_gt : ∀ i : Fin g, w ⟨ℓ + 1 + i.1, by omega⟩ =
      gateFn i (w ⟨in1 i, by have := hin1 i; omega⟩)
               (w ⟨in2 i, by have := hin2 i; omega⟩)) :
    w = circEvalFoldl in1 in2 hin1 hin2 gateFn x := by
  funext j
  rcases j with ⟨m, hm⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases h1 : m < ℓ
      · rw [circEvalFoldl_input _ _ _ _ _ _ ⟨m, hm⟩ h1]
        exact h_in ⟨m, h1⟩
      · by_cases h2 : m = ℓ
        · subst h2
          rw [circEvalFoldl_false]
          exact h_fls
        · let i : Fin g := ⟨m - (ℓ + 1), by omega⟩
          have hmeq : (⟨m, hm⟩ : Fin (ℓ + 1 + g)) = ⟨ℓ + 1 + i.1, by omega⟩ :=
            Fin.ext (by dsimp [i]; omega)
          rw [hmeq, h_gt i, circEvalFoldl_gate]
          have h1eq := ih (in1 i) (by have := hin1 i; dsimp [i] at this ⊢; omega)
            (by have := hin1 i; omega)
          have h2eq := ih (in2 i) (by have := hin2 i; dsimp [i] at this ⊢; omega)
            (by have := hin2 i; omega)
          rw [h1eq, h2eq]

/-- Packaged fan-in-2 Boolean circuit with `nIn` inputs and wire `nIn` fixed to `false`. -/
structure WireCirc (nIn : ℕ) where
  numGates : ℕ
  in1 : Fin numGates → ℕ
  in2 : Fin numGates → ℕ
  hin1 : ∀ i : Fin numGates, in1 i < nIn + 1 + i.1
  hin2 : ∀ i : Fin numGates, in2 i < nIn + 1 + i.1
  fn : Fin numGates → Bool → Bool → Bool

def WireCirc.eval {nIn : ℕ} (c : WireCirc nIn) (x : Fin nIn → Bool) :
    Fin (nIn + 1 + c.numGates) → Bool :=
  circEvalFoldl c.in1 c.in2 c.hin1 c.hin2 c.fn x

def WireCirc.evalNat {nIn : ℕ} (c : WireCirc nIn) (x : Fin nIn → Bool) (w : ℕ) : Bool :=
  if h : w < nIn + 1 + c.numGates then c.eval x ⟨w, h⟩ else false

def WireCirc.empty (nIn : ℕ) : WireCirc nIn where
  numGates := 0
  in1 := Fin.elim0
  in2 := Fin.elim0
  hin1 := fun i => Fin.elim0 i
  hin2 := fun i => Fin.elim0 i
  fn := Fin.elim0

def WireCirc.push {nIn : ℕ} (c : WireCirc nIn) (a b : ℕ)
    (ha : a < nIn + 1 + c.numGates) (hb : b < nIn + 1 + c.numGates)
    (f : Bool → Bool → Bool) : WireCirc nIn where
  numGates := c.numGates + 1
  in1 := fun i => if h : i.1 < c.numGates then c.in1 ⟨i.1, h⟩ else a
  in2 := fun i => if h : i.1 < c.numGates then c.in2 ⟨i.1, h⟩ else b
  hin1 := fun i => by
    split_ifs with h
    · exact c.hin1 ⟨i.1, h⟩
    · have : i.1 = c.numGates := by have := i.2; omega
      omega
  hin2 := fun i => by
    split_ifs with h
    · exact c.hin2 ⟨i.1, h⟩
    · have : i.1 = c.numGates := by have := i.2; omega
      omega
  fn := fun i => if h : i.1 < c.numGates then c.fn ⟨i.1, h⟩ else f

def WireCirc.Extends {nIn : ℕ} (c₁ c₂ : WireCirc nIn) : Prop :=
  c₁.numGates ≤ c₂.numGates ∧
  ∀ (x : Fin nIn → Bool) (w : ℕ), w < nIn + 1 + c₁.numGates →
    c₂.evalNat x w = c₁.evalNat x w

lemma WireCirc.Extends.refl {nIn : ℕ} (c : WireCirc nIn) : c.Extends c :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

lemma WireCirc.Extends.trans {nIn : ℕ} {c₁ c₂ c₃ : WireCirc nIn}
    (h12 : c₁.Extends c₂) (h23 : c₂.Extends c₃) : c₁.Extends c₃ :=
  ⟨h12.1.trans h23.1, fun x w hw =>
    (h23.2 x w (by have := h12.1; omega)).trans (h12.2 x w hw)⟩

lemma WireCirc.evalNat_input {nIn : ℕ} (c : WireCirc nIn) (x : Fin nIn → Bool)
    (j : ℕ) (hj : j < nIn) : c.evalNat x j = x ⟨j, hj⟩ := by
  unfold WireCirc.evalNat WireCirc.eval
  rw [dif_pos (by omega)]
  exact circEvalFoldl_input _ _ _ _ _ _ ⟨j, by omega⟩ hj

lemma WireCirc.evalNat_false {nIn : ℕ} (c : WireCirc nIn) (x : Fin nIn → Bool) :
    c.evalNat x nIn = false := by
  unfold WireCirc.evalNat WireCirc.eval
  rw [dif_pos (by omega)]
  exact circEvalFoldl_false _ _ _ _ _ _

lemma WireCirc.evalNat_gate {nIn : ℕ} (c : WireCirc nIn) (x : Fin nIn → Bool)
    (i : Fin c.numGates) :
    c.evalNat x (nIn + 1 + i.1) = c.fn i (c.evalNat x (c.in1 i)) (c.evalNat x (c.in2 i)) := by
  unfold WireCirc.evalNat WireCirc.eval
  rw [dif_pos (by omega), dif_pos (by have := c.hin1 i; omega),
    dif_pos (by have := c.hin2 i; omega)]
  exact circEvalFoldl_gate _ _ _ _ _ _ i

lemma WireCirc.extends_push {nIn : ℕ} (c : WireCirc nIn) (a b : ℕ)
    (ha : a < nIn + 1 + c.numGates) (hb : b < nIn + 1 + c.numGates)
    (f : Bool → Bool → Bool) : c.Extends (c.push a b ha hb f) := by
  refine ⟨Nat.le_succ _, fun x w hw => ?_⟩
  induction w using Nat.strongRecOn with
  | ind w ih =>
      by_cases h1 : w < nIn
      · rw [WireCirc.evalNat_input _ x w h1, WireCirc.evalNat_input _ x w h1]
      · by_cases h2 : w = nIn
        · subst h2
          rw [WireCirc.evalNat_false, WireCirc.evalNat_false]
        · let i : Fin c.numGates := ⟨w - (nIn + 1), by omega⟩
          let i' : Fin (c.push a b ha hb f).numGates := ⟨w - (nIn + 1), by dsimp [WireCirc.push]; omega⟩
          have hw1 : w = nIn + 1 + i.1 := by dsimp [i]; omega
          have hw2 : w = nIn + 1 + i'.1 := by dsimp [i']; omega
          conv_lhs => rw [hw2]
          conv_rhs => rw [hw1]
          rw [WireCirc.evalNat_gate, WireCirc.evalNat_gate]
          have hlt : i'.1 < c.numGates := i.2
          have hin1' : (c.push a b ha hb f).in1 i' = c.in1 i := by
            simp only [WireCirc.push, hlt, ↓reduceDIte]; rfl
          have hin2' : (c.push a b ha hb f).in2 i' = c.in2 i := by
            simp only [WireCirc.push, hlt, ↓reduceDIte]; rfl
          have hfn' : (c.push a b ha hb f).fn i' = c.fn i := by
            simp only [WireCirc.push, hlt, ↓reduceDIte]; rfl
          rw [hin1', hin2', hfn']
          rw [ih (c.in1 i) (by have := c.hin1 i; omega) (by have := c.hin1 i; omega),
              ih (c.in2 i) (by have := c.hin2 i; omega) (by have := c.hin2 i; omega)]

lemma WireCirc.evalNat_push_last {nIn : ℕ} (c : WireCirc nIn) (a b : ℕ)
    (ha : a < nIn + 1 + c.numGates) (hb : b < nIn + 1 + c.numGates)
    (f : Bool → Bool → Bool) (x : Fin nIn → Bool) :
    (c.push a b ha hb f).evalNat x (nIn + 1 + c.numGates) =
      f (c.evalNat x a) (c.evalNat x b) := by
  let i' : Fin (c.push a b ha hb f).numGates := ⟨c.numGates, by dsimp [WireCirc.push]; omega⟩
  have hnot : ¬ (i'.1 < c.numGates) := Nat.lt_irrefl _
  have hin1' : (c.push a b ha hb f).in1 i' = a := by simp [WireCirc.push, hnot]
  have hin2' : (c.push a b ha hb f).in2 i' = b := by simp [WireCirc.push, hnot]
  have hfn' : (c.push a b ha hb f).fn i' = f := by simp [WireCirc.push, hnot]
  have h1 : (c.push a b ha hb f).evalNat x (nIn + 1 + c.numGates) =
      (c.push a b ha hb f).fn i'
        ((c.push a b ha hb f).evalNat x ((c.push a b ha hb f).in1 i'))
        ((c.push a b ha hb f).evalNat x ((c.push a b ha hb f).in2 i')) :=
    WireCirc.evalNat_gate (c.push a b ha hb f) x i'
  rw [hin1', hin2', hfn'] at h1
  rw [h1, (c.extends_push a b ha hb f).2 x a ha, (c.extends_push a b ha hb f).2 x b hb]

/-! ### Bit-vector & `bitsToNat` helper lemmas -/

private lemma testBit_add_two_pow_of_lt {a m : ℕ} (ha : a < 2 ^ m) (j : ℕ) :
    (a + 2 ^ m).testBit j = if j = m then true else a.testBit j := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjm : j = m
  · subst hjm
    rw [if_pos rfl]
    have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
    rw [hdiv]; rfl
  · rw [if_neg hjm]
    by_cases hlt : j < m
    · have hm : m = j + (m - j) := by omega
      have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add, ← hm]
      have hdiv : (a + 2 ^ m) / 2 ^ j = a / 2 ^ j + 2 ^ (m - j) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      have heven : 2 ∣ 2 ^ (m - j) := by
        have hpos : 1 ≤ m - j := by omega
        obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
        rw [hk, pow_succ]; exact dvd_mul_left 2 _
      rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, add_zero, Nat.mod_mod]
    · have hgt : m + 1 ≤ j := by omega
      have hle : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
      have h1 : a + 2 ^ m < 2 ^ j := by rw [pow_succ] at hle; omega
      have h2 : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

lemma bitsToNat_testBit {m : ℕ} (b : Fin m → Bool) (j : ℕ) :
    (bitsToNat b).testBit j = if h : j < m then b ⟨j, h⟩ else false := by
  induction m generalizing j with
  | zero => simp [bitsToNat]
  | succ m ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      change (bitsToNat (fun i : Fin m => b i.castSucc) +
        if b (Fin.last m) then 2 ^ m else 0).testBit j = _
      have hlt : bitsToNat (fun i : Fin m => b i.castSucc) < 2 ^ m := bitsToNat_lt _
      by_cases hj : j < m
      · have hjm : j < m + 1 := by omega
        rw [dif_pos hjm]
        cases hb : b (Fin.last m)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [ih (fun i : Fin m => b i.castSucc) j, dif_pos hj]; rfl
        · simp only [↓reduceIte]
          rw [testBit_add_two_pow_of_lt hlt, if_neg (by omega),
            ih (fun i : Fin m => b i.castSucc) j, dif_pos hj]
          rfl
      · by_cases hjeq : j = m
        · subst hjeq
          rw [dif_pos (Nat.lt_succ_self j)]
          cases hb : b (Fin.last j)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [ih (fun i : Fin j => b i.castSucc) j, dif_neg (lt_irrefl j)]
            exact hb.symm
          · simp only [↓reduceIte]
            rw [testBit_add_two_pow_of_lt hlt, if_pos rfl]
            exact hb.symm
        · have hnot : ¬ (j < m + 1) := by omega
          rw [dif_neg hnot]
          have hgt : bitsToNat (fun i : Fin m => b i.castSucc) +
              (if b (Fin.last m) then 2 ^ m else 0) < 2 ^ j := by
            have hle : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            split_ifs <;> rw [pow_succ] at hle <;> omega
          exact Nat.testBit_lt_two_pow hgt

lemma bitsToNat_of_testBit {m : ℕ} (n : ℕ) (hn : n < 2 ^ m) :
    bitsToNat (fun i : Fin m => n.testBit i.1) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitsToNat_testBit]
  by_cases hj : j < m
  · rw [dif_pos hj]
  · rw [dif_neg hj]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma bitsToNat_bitVec_getLsbD {w : ℕ} (v : BitVec w) :
    bitsToNat (fun i : Fin w => v.getLsbD i.1) = v.toNat := by
  have h1 : (fun i : Fin w => v.getLsbD i.1) = (fun i : Fin w => v.toNat.testBit i.1) := by
    funext i; rfl
  rw [h1]
  exact bitsToNat_of_testBit v.toNat v.isLt

lemma bitVec_ofNat_bitsToNat_getLsbD {w : ℕ} (b : Fin w → Bool) (i : Fin w) :
    (BitVec.ofNat w (bitsToNat b)).getLsbD i.1 = b i := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true i.2, Bool.true_and, bitsToNat_testBit, dif_pos i.2]

lemma bitsToNat_not_add {w : ℕ} (b : Fin w → Bool) :
    bitsToNat b + bitsToNat (fun i => !b i) + 1 = 2 ^ w := by
  induction w with
  | zero => simp [bitsToNat]
  | succ w ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h := ih (fun i => b i.castSucc)
      change bitsToNat (fun i : Fin w => b i.castSucc) +
        bitsToNat (fun i : Fin w => !b i.castSucc) + 1 = 2 ^ w at h
      have hlast : (if b (Fin.last w) then 2 ^ w else 0) +
          (if !b (Fin.last w) then 2 ^ w else 0) = 2 ^ w := by
        cases b (Fin.last w) <;> simp
      rw [pow_succ]
      change (bitsToNat (fun i : Fin w => b i.castSucc) +
          if b (Fin.last w) then 2 ^ w else 0) +
        (bitsToNat (fun i : Fin w => !b i.castSucc) +
          if !b (Fin.last w) then 2 ^ w else 0) + 1 = 2 ^ w * 2
      omega

/-! ### Composable circuit builders (`CBit`, `CVec`) -/

/-- A circuit extending `c₀` by at most `bound` gates computing a single Boolean `spec`. -/
structure CBit {nIn : ℕ} (c₀ : WireCirc nIn) (spec : (Fin nIn → Bool) → Bool) (bound : ℕ) where
  circ : WireCirc nIn
  wire : ℕ
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + bound
  hwire : wire < nIn + 1 + circ.numGates
  heval : ∀ x, circ.evalNat x wire = spec x

/-- A circuit extending `c₀` by at most `bound` gates computing an `m`-bit vector `spec`. -/
structure CVec {nIn : ℕ} (c₀ : WireCirc nIn) (m : ℕ)
    (spec : (Fin nIn → Bool) → Fin m → Bool) (bound : ℕ) where
  circ : WireCirc nIn
  wires : Fin m → ℕ
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + bound
  hwires : ∀ i, wires i < nIn + 1 + circ.numGates
  heval : ∀ x i, circ.evalNat x (wires i) = spec x i

def cGate {nIn : ℕ} (c : WireCirc nIn) {s₁ s₂ : (Fin nIn → Bool) → Bool}
    (a b : ℕ) (ha : a < nIn + 1 + c.numGates) (hb : b < nIn + 1 + c.numGates)
    (hsa : ∀ x, c.evalNat x a = s₁ x) (hsb : ∀ x, c.evalNat x b = s₂ x)
    (f : Bool → Bool → Bool) :
    CBit c (fun x => f (s₁ x) (s₂ x)) 1 where
  circ := c.push a b ha hb f
  wire := nIn + 1 + c.numGates
  ext := c.extends_push a b ha hb f
  hbound := le_rfl
  hwire := by dsimp [WireCirc.push]; omega
  heval := fun x => by rw [WireCirc.evalNat_push_last, hsa x, hsb x]

def cConst {nIn : ℕ} (c : WireCirc nIn) (v : Bool) :
    CBit c (fun _ => v) 1 :=
  if hv : v = false then
    { circ := c
      wire := nIn
      ext := WireCirc.Extends.refl c
      hbound := Nat.le_succ _
      hwire := by omega
      heval := fun x => by rw [hv, c.evalNat_false] }
  else
    cGate c nIn nIn (by omega) (by omega)
      (fun x => c.evalNat_false x) (fun x => c.evalNat_false x) (fun _ _ => v)

def cMux {nIn : ℕ} (c : WireCirc nIn) {ss sa sb : (Fin nIn → Bool) → Bool}
    (s a b : ℕ) (hs : s < nIn + 1 + c.numGates) (ha : a < nIn + 1 + c.numGates)
    (hb : b < nIn + 1 + c.numGates)
    (hss : ∀ x, c.evalNat x s = ss x) (hsa : ∀ x, c.evalNat x a = sa x)
    (hsb : ∀ x, c.evalNat x b = sb x) :
    CBit c (fun x => if ss x then sb x else sa x) 3 :=
  let g1 := cGate c s a hs ha hss hsa (fun sv av => !sv && av)
  let g2 := cGate g1.circ s b (by have := g1.ext.1; omega) (by have := g1.ext.1; omega)
    (fun x => by rw [g1.ext.2 x s hs, hss x])
    (fun x => by rw [g1.ext.2 x b hb, hsb x])
    (fun sv bv => sv && bv)
  let g3 := cGate g2.circ g1.wire g2.wire
    (by have := g1.hwire; have := g2.ext.1; omega) g2.hwire
    (fun x => by rw [g2.ext.2 x g1.wire g1.hwire, g1.heval x])
    g2.heval (fun u v => u || v)
  { circ := g3.circ
    wire := g3.wire
    ext := g1.ext.trans (g2.ext.trans g3.ext)
    hbound := by have := g1.hbound; have := g2.hbound; have := g3.hbound; omega
    hwire := g3.hwire
    heval := fun x => by
      rw [g3.heval x]
      cases ss x <;> simp }

def cOrList {nIn : ℕ} (c : WireCirc nIn) :
    (ws : List (Σ' (w : ℕ) (sp : (Fin nIn → Bool) → Bool),
      w < nIn + 1 + c.numGates ∧ ∀ x, c.evalNat x w = sp x)) →
    CBit c (fun x => ws.any (fun item => item.2.1 x)) ws.length
  | [] =>
      { circ := c
        wire := nIn
        ext := WireCirc.Extends.refl c
        hbound := le_rfl
        hwire := by omega
        heval := fun x => by simp [c.evalNat_false] }
  | item :: rest =>
      let r := cOrList c rest
      let g := cGate r.circ item.1 r.wire
        (by have := item.2.2.1; have := r.ext.1; omega) r.hwire
        (fun x => by rw [r.ext.2 x item.1 item.2.2.1, item.2.2.2 x])
        r.heval (fun a b => a || b)
      { circ := g.circ
        wire := g.wire
        ext := r.ext.trans g.ext
        hbound := by have := r.hbound; have := g.hbound; simp; omega
        hwire := g.hwire
        heval := fun x => by rw [g.heval x]; simp }

def cAndList {nIn : ℕ} (c : WireCirc nIn) :
    (ws : List (Σ' (w : ℕ) (sp : (Fin nIn → Bool) → Bool),
      w < nIn + 1 + c.numGates ∧ ∀ x, c.evalNat x w = sp x)) →
    CBit c (fun x => ws.all (fun item => item.2.1 x)) (ws.length + 1)
  | [] =>
      let r := cConst c true
      { circ := r.circ
        wire := r.wire
        ext := r.ext
        hbound := by have := r.hbound; simp; omega
        hwire := r.hwire
        heval := fun x => by rw [r.heval x]; simp }
  | item :: rest =>
      let r := cAndList c rest
      let g := cGate r.circ item.1 r.wire
        (by have := item.2.2.1; have := r.ext.1; omega) r.hwire
        (fun x => by rw [r.ext.2 x item.1 item.2.2.1, item.2.2.2 x])
        r.heval (fun a b => a && b)
      { circ := g.circ
        wire := g.wire
        ext := r.ext.trans g.ext
        hbound := by have := r.hbound; have := g.hbound; simp; omega
        hwire := g.hwire
        heval := fun x => by rw [g.heval x]; simp }

/-- Build an `m`-bit vector sequentially by applying a per-index bit builder that knows `c₀.Extends c`. -/
def cBuildVec {nIn : ℕ} (c₀ : WireCirc nIn) (m : ℕ) (cost : ℕ)
    (spec : (Fin nIn → Bool) → Fin m → Bool)
    (step : ∀ (i : Fin m) (c : WireCirc nIn), c₀.Extends c →
      CBit c (fun x => spec x i) cost) :
    CVec c₀ m spec (m * cost) := by
  induction m with
  | zero =>
      exact
        { circ := c₀
          wires := Fin.elim0
          ext := WireCirc.Extends.refl c₀
          hbound := by simp
          hwires := fun i => Fin.elim0 i
          heval := fun _ i => Fin.elim0 i }
  | succ m ih =>
      let prev := ih (fun x i => spec x i.castSucc) (fun i c h => step i.castSucc c h)
      let last := step (Fin.last m) prev.circ prev.ext
      refine
        { circ := last.circ
          wires := Fin.snoc prev.wires last.wire
          ext := prev.ext.trans last.ext
          hbound := by
            have h1 := prev.hbound
            have h2 := last.hbound
            rw [Nat.succ_mul]
            omega
          hwires := fun i => ?_
          heval := fun x i => ?_ }
      · refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc, last.hwire]
        · intro j
          simp only [Fin.snoc_castSucc]
          have := prev.hwires j; have := last.ext.1; omega
      · refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc, last.heval]
        · intro j
          simp only [Fin.snoc_castSucc]
          rw [last.ext.2 x (prev.wires j) (prev.hwires j), prev.heval x j]

/-- Bitwise AND of all `m` wires of a `CVec` in `m + 1` gates. -/
def cAllFin {nIn m : ℕ} (c : WireCirc nIn) {s : (Fin nIn → Bool) → Fin m → Bool}
    (w : Fin m → ℕ) (hw : ∀ i, w i < nIn + 1 + c.numGates)
    (hs : ∀ x i, c.evalNat x (w i) = s x i) :
    CBit c (fun x => decide (∀ i : Fin m, s x i = true)) (m + 1) := by
  induction m generalizing c with
  | zero =>
      let r := cConst c true
      exact
        { circ := r.circ
          wire := r.wire
          ext := r.ext
          hbound := r.hbound
          hwire := r.hwire
          heval := fun x => by rw [r.heval x]; simp }
  | succ m ih =>
      let prev := ih c (fun i => w i.castSucc) (fun i => hw i.castSucc) (fun x i => hs x i.castSucc)
      let g := cGate prev.circ prev.wire (w (Fin.last m))
        prev.hwire (by have := hw (Fin.last m); have := prev.ext.1; omega)
        prev.heval (fun x => by rw [prev.ext.2 x _ (hw (Fin.last m)), hs x (Fin.last m)])
        (fun a b => a && b)
      exact
        { circ := g.circ
          wire := g.wire
          ext := prev.ext.trans g.ext
          hbound := by have := prev.hbound; have := g.hbound; omega
          hwire := g.hwire
          heval := fun x => by
            rw [g.heval x]
            by_cases hall : ∀ i : Fin (m + 1), s x i = true
            · rw [decide_eq_true hall, decide_eq_true (fun i : Fin m => hall i.castSucc),
                hall (Fin.last m)]
              rfl
            · rw [decide_eq_false hall]
              by_cases h1 : ∀ i : Fin m, s x i.castSucc = true
              · have hlast : s x (Fin.last m) = false := by
                  cases h : s x (Fin.last m)
                  · rfl
                  · exfalso; apply hall; intro i
                    refine Fin.lastCases h h1 i
                rw [decide_eq_true h1, hlast]; rfl
              · rw [decide_eq_false h1]; rfl }

/-- Bitwise OR of all `m` wires of a `CVec` in `m` gates. -/
def cAnyFin {nIn m : ℕ} (c : WireCirc nIn) {s : (Fin nIn → Bool) → Fin m → Bool}
    (w : Fin m → ℕ) (hw : ∀ i, w i < nIn + 1 + c.numGates)
    (hs : ∀ x i, c.evalNat x (w i) = s x i) :
    CBit c (fun x => decide (∃ i : Fin m, s x i = true)) m := by
  induction m generalizing c with
  | zero =>
      exact
        { circ := c
          wire := nIn
          ext := WireCirc.Extends.refl c
          hbound := le_rfl
          hwire := by omega
          heval := fun x => by rw [c.evalNat_false]; simp }
  | succ m ih =>
      let prev := ih c (fun i => w i.castSucc) (fun i => hw i.castSucc) (fun x i => hs x i.castSucc)
      let g := cGate prev.circ prev.wire (w (Fin.last m))
        prev.hwire (by have := hw (Fin.last m); have := prev.ext.1; omega)
        prev.heval (fun x => by rw [prev.ext.2 x _ (hw (Fin.last m)), hs x (Fin.last m)])
        (fun a b => a || b)
      exact
        { circ := g.circ
          wire := g.wire
          ext := prev.ext.trans g.ext
          hbound := by have := prev.hbound; have := g.hbound; omega
          hwire := g.hwire
          heval := fun x => by
            rw [g.heval x]
            by_cases hex : ∃ i : Fin (m + 1), s x i = true
            · rw [decide_eq_true hex]
              rcases hex with ⟨i, hi⟩
              refine Fin.lastCases ?_ ?_ i hi
              · intro hlast; rw [hlast]; simp
              · intro j hj
                have h1 : ∃ k : Fin m, s x k.castSucc = true := ⟨j, hj⟩
                rw [decide_eq_true h1]; rfl
            · rw [decide_eq_false hex]
              have h1 : ¬ ∃ k : Fin m, s x k.castSucc = true := fun ⟨k, hk⟩ => hex ⟨k.castSucc, hk⟩
              have hlast : s x (Fin.last m) = false := by
                cases h : s x (Fin.last m)
                · rfl
                · exact absurd ⟨Fin.last m, h⟩ hex
              rw [decide_eq_false h1, hlast]; rfl }

/-- Bitwise equality of two `m`-bit vectors in `2 * m + 1` gates. -/
def cEqVec {nIn m : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → Fin m → Bool}
    (wa wb : Fin m → ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CBit c (fun x => decide (sa x = sb x)) (2 * m + 1) :=
  let eqBits := cBuildVec c m 1 (fun x i => sa x i == sb x i)
    (fun i c' hext =>
      cGate c' (wa i) (wb i)
        (by have := hwa i; have := hext.1; omega)
        (by have := hwb i; have := hext.1; omega)
        (fun x => by rw [hext.2 x (wa i) (hwa i), hsa x i])
        (fun x => by rw [hext.2 x (wb i) (hwb i), hsb x i])
        (fun a b => a == b))
  let allEq := cAllFin eqBits.circ eqBits.wires eqBits.hwires eqBits.heval
  { circ := allEq.circ
    wire := allEq.wire
    ext := eqBits.ext.trans allEq.ext
    hbound := by have := eqBits.hbound; have := allEq.hbound; omega
    hwire := allEq.hwire
    heval := fun x => by
      rw [allEq.heval x]
      have hiff : (∀ i : Fin m, (sa x i == sb x i) = true) ↔ sa x = sb x := by
        simp [funext_iff]
      by_cases h : sa x = sb x
      · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
      · rw [decide_eq_false (fun hc => h (hiff.mp hc)), decide_eq_false h] }

/-- Equality of an `m`-bit vector against a constant `m`-bit pattern in `2 * m + 1` gates. -/
def cEqConst {nIn m : ℕ} (c : WireCirc nIn) {sa : (Fin nIn → Bool) → Fin m → Bool}
    (wa : Fin m → ℕ) (pat : Fin m → Bool)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) :
    CBit c (fun x => decide (sa x = pat)) (2 * m + 1) :=
  let eqBits := cBuildVec c m 1 (fun x i => sa x i == pat i)
    (fun i c' hext =>
      cGate c' (wa i) nIn
        (by have := hwa i; have := hext.1; omega) (by omega)
        (fun x => by rw [hext.2 x (wa i) (hwa i), hsa x i])
        (fun x => c'.evalNat_false x)
        (fun a _ => a == pat i))
  let allEq := cAllFin eqBits.circ eqBits.wires eqBits.hwires eqBits.heval
  { circ := allEq.circ
    wire := allEq.wire
    ext := eqBits.ext.trans allEq.ext
    hbound := by have := eqBits.hbound; have := allEq.hbound; omega
    hwire := allEq.hwire
    heval := fun x => by
      rw [allEq.heval x]
      have hiff : (∀ i : Fin m, (sa x i == pat i) = true) ↔ sa x = pat := by
        simp [funext_iff]
      by_cases h : sa x = pat
      · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
      · rw [decide_eq_false (fun hc => h (hiff.mp hc)), decide_eq_false h] }

/-- Vector 2-to-1 multiplexer in `3 * m` gates. -/
def cMuxVec {nIn m : ℕ} (c : WireCirc nIn)
    {ss : (Fin nIn → Bool) → Bool} {sa sb : (Fin nIn → Bool) → Fin m → Bool}
    (s : ℕ) (wa wb : Fin m → ℕ)
    (hs : s < nIn + 1 + c.numGates)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hss : ∀ x, c.evalNat x s = ss x)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CVec c m (fun x i => if ss x then sb x i else sa x i) (3 * m) :=
  let r := cBuildVec c m 3 (fun x i => if ss x then sb x i else sa x i)
    (fun i c' hext =>
      cMux c' s (wa i) (wb i)
        (by have := hext.1; omega)
        (by have := hwa i; have := hext.1; omega)
        (by have := hwb i; have := hext.1; omega)
        (fun x => by rw [hext.2 x s hs, hss x])
        (fun x => by rw [hext.2 x (wa i) (hwa i), hsa x i])
        (fun x => by rw [hext.2 x (wb i) (hwb i), hsb x i]))
  { circ := r.circ
    wires := r.wires
    ext := r.ext
    hbound := by have := r.hbound; omega
    hwires := r.hwires
    heval := r.heval }

/-- Bitwise XOR of two `m`-bit vectors in `m` gates. -/
def cXorVec {nIn m : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → Fin m → Bool}
    (wa wb : Fin m → ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CVec c m (fun x i => xor (sa x i) (sb x i)) m :=
  let r := cBuildVec c m 1 (fun x i => xor (sa x i) (sb x i))
    (fun i c' hext =>
      cGate c' (wa i) (wb i)
        (by have := hwa i; have := hext.1; omega)
        (by have := hwb i; have := hext.1; omega)
        (fun x => by rw [hext.2 x (wa i) (hwa i), hsa x i])
        (fun x => by rw [hext.2 x (wb i) (hwb i), hsb x i])
        xor)
  { circ := r.circ
    wires := r.wires
    ext := r.ext
    hbound := by have := r.hbound; omega
    hwires := r.hwires
    heval := r.heval }

/-- Bitwise NOT of an `m`-bit vector in `m` gates. -/
def cNotVec {nIn m : ℕ} (c : WireCirc nIn) {sa : (Fin nIn → Bool) → Fin m → Bool}
    (wa : Fin m → ℕ) (hwa : ∀ i, wa i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) :
    CVec c m (fun x i => !sa x i) m :=
  let r := cBuildVec c m 1 (fun x i => !sa x i)
    (fun i c' hext =>
      cGate c' (wa i) nIn
        (by have := hwa i; have := hext.1; omega) (by omega)
        (fun x => by rw [hext.2 x (wa i) (hwa i), hsa x i])
        (fun x => c'.evalNat_false x)
        (fun a _ => !a))
  { circ := r.circ
    wires := r.wires
    ext := r.ext
    hbound := by have := r.hbound; omega
    hwires := r.hwires
    heval := r.heval }

/-! ### Ripple-carry adder (yielding `add`, `sub`, and `<` simultaneously) -/

/-- Pure ripple-carry addition returning `(sumBits, carryOut)`. -/
def rippleAdd : {m : ℕ} → (Fin m → Bool) → (Fin m → Bool) → Bool → (Fin m → Bool) × Bool
  | 0, _, _, cin => (Fin.elim0, cin)
  | m + 1, a, b, cin =>
      let (sPrev, cMid) := rippleAdd (fun i => a i.castSucc) (fun i => b i.castSucc) cin
      let ai := a (Fin.last m)
      let bi := b (Fin.last m)
      let sBit := xor (xor ai bi) cMid
      let cOut := (ai && bi) || (xor ai bi && cMid)
      (Fin.snoc sPrev sBit, cOut)

lemma rippleAdd_spec {m : ℕ} (a b : Fin m → Bool) (cin : Bool) :
    bitsToNat (rippleAdd a b cin).1 + (if (rippleAdd a b cin).2 then 2 ^ m else 0) =
    bitsToNat a + bitsToNat b + (if cin then 1 else 0) := by
  induction m with
  | zero =>
      simp only [rippleAdd, bitsToNat, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, zero_add]
  | succ m ih =>
      have hprev := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      set res := rippleAdd (fun i : Fin m => a i.castSucc) (fun i : Fin m => b i.castSucc) cin
      have hs : bitsToNat (rippleAdd a b cin).1 =
          bitsToNat res.1 + if xor (xor (a (Fin.last m)) (b (Fin.last m))) res.2 then 2 ^ m else 0 := by
        unfold bitsToNat
        rw [Fin.sum_univ_castSucc]
        simp [rippleAdd, res]
      have ha : bitsToNat a = bitsToNat (fun i : Fin m => a i.castSucc) +
          if a (Fin.last m) then 2 ^ m else 0 := by
        unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
      have hb : bitsToNat b = bitsToNat (fun i : Fin m => b i.castSucc) +
          if b (Fin.last m) then 2 ^ m else 0 := by
        unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
      have hbit :
          (if xor (xor (a (Fin.last m)) (b (Fin.last m))) res.2 then 2 ^ m else 0) +
          (if ((a (Fin.last m) && b (Fin.last m)) ||
              (xor (a (Fin.last m)) (b (Fin.last m)) && res.2)) then 2 ^ (m + 1) else 0) =
          (if a (Fin.last m) then 2 ^ m else 0) + (if b (Fin.last m) then 2 ^ m else 0) +
          (if res.2 then 2 ^ m else 0) := by
        rw [pow_succ]
        cases a (Fin.last m) <;> cases b (Fin.last m) <;> cases res.2 <;> simp <;> omega
      have hc : (rippleAdd a b cin).2 =
          ((a (Fin.last m) && b (Fin.last m)) ||
            (xor (a (Fin.last m)) (b (Fin.last m)) && res.2)) := rfl
      rw [hs, hc, ha, hb]
      omega

lemma rippleAdd_add_bitVec {w : ℕ} (x y : BitVec w) :
    (rippleAdd (fun i : Fin w => x.getLsbD i.1) (fun i : Fin w => y.getLsbD i.1) false).1 =
    fun i : Fin w => (x + y).getLsbD i.1 := by
  have hspec := rippleAdd_spec (fun i : Fin w => x.getLsbD i.1) (fun i : Fin w => y.getLsbD i.1) false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bitsToNat_bitVec_getLsbD] at hspec
  have hlt := bitsToNat_lt (rippleAdd (fun i : Fin w => x.getLsbD i.1)
    (fun i : Fin w => y.getLsbD i.1) false).1
  have hmod : bitsToNat (rippleAdd (fun i : Fin w => x.getLsbD i.1)
      (fun i : Fin w => y.getLsbD i.1) false).1 = (x + y).toNat := by
    rw [BitVec.toNat_add]
    have hmod_eq : (bitsToNat (rippleAdd (fun i : Fin w => x.getLsbD i.1)
        (fun i : Fin w => y.getLsbD i.1) false).1) % 2 ^ w = (x.toNat + y.toNat) % 2 ^ w := by
      rw [← hspec]
      split_ifs
      · rw [Nat.add_mod_right]
      · simp
    rwa [Nat.mod_eq_of_lt hlt] at hmod_eq
  funext i
  change _ = (x + y).toNat.testBit i.1
  rw [← hmod, bitsToNat_testBit, dif_pos i.2]

lemma rippleAdd_sub_bitVec {w : ℕ} (x y : BitVec w) :
    (rippleAdd (fun i : Fin w => x.getLsbD i.1) (fun i : Fin w => !y.getLsbD i.1) true).1 =
    fun i : Fin w => (x - y).getLsbD i.1 := by
  have hspec := rippleAdd_spec (fun i : Fin w => x.getLsbD i.1) (fun i : Fin w => !y.getLsbD i.1) true
  have hnot := bitsToNat_not_add (fun i : Fin w => y.getLsbD i.1)
  simp only [↓reduceIte, bitsToNat_bitVec_getLsbD] at hspec hnot
  have hlt := bitsToNat_lt (rippleAdd (fun i : Fin w => x.getLsbD i.1)
    (fun i : Fin w => !y.getLsbD i.1) true).1
  have hmod : bitsToNat (rippleAdd (fun i : Fin w => x.getLsbD i.1)
      (fun i : Fin w => !y.getLsbD i.1) true).1 = (x - y).toNat := by
    rw [BitVec.toNat_sub]
    have hy := y.isLt
    have hrhs : (x.toNat + bitsToNat (fun i : Fin w => !y.getLsbD i.1)) + 1 =
        2 ^ w - y.toNat + x.toNat := by omega
    have hmod_eq : (bitsToNat (rippleAdd (fun i : Fin w => x.getLsbD i.1)
        (fun i : Fin w => !y.getLsbD i.1) true).1) % 2 ^ w =
        (2 ^ w - y.toNat + x.toNat) % 2 ^ w := by
      rw [← hrhs, ← hspec]
      split_ifs
      · rw [Nat.add_mod_right]
      · simp
    rwa [Nat.mod_eq_of_lt hlt] at hmod_eq
  funext i
  change _ = (x - y).toNat.testBit i.1
  rw [← hmod, bitsToNat_testBit, dif_pos i.2]

lemma rippleAdd_lt_iff {m : ℕ} (a b : Fin m → Bool) :
    (!(rippleAdd a (fun i => !b i) true).2) = decide (bitsToNat a < bitsToNat b) := by
  have hspec := rippleAdd_spec a (fun i => !b i) true
  have hnot := bitsToNat_not_add b
  have hlt := bitsToNat_lt (rippleAdd a (fun i => !b i) true).1
  simp only [↓reduceIte] at hspec
  cases hc : (rippleAdd a (fun i => !b i) true).2
  · rw [hc, if_neg Bool.false_ne_true] at hspec
    have hltab : bitsToNat a < bitsToNat b := by omega
    rw [decide_eq_true hltab]; rfl
  · rw [hc, if_pos rfl] at hspec
    have hge : ¬ (bitsToNat a < bitsToNat b) := by omega
    rw [decide_eq_false hge]; rfl

/-- Bundled result of a ripple-carry adder circuit (sum wires + carry-out wire). -/
structure CRipple {nIn m : ℕ} (c₀ : WireCirc nIn)
    (sa sb : (Fin nIn → Bool) → Fin m → Bool) (scin : (Fin nIn → Bool) → Bool)
    (bound : ℕ) where
  circ : WireCirc nIn
  sumW : Fin m → ℕ
  coutW : ℕ
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + bound
  hsumW : ∀ i, sumW i < nIn + 1 + circ.numGates
  hcoutW : coutW < nIn + 1 + circ.numGates
  hsumEval : ∀ x i, circ.evalNat x (sumW i) = (rippleAdd (sa x) (sb x) (scin x)).1 i
  hcoutEval : ∀ x, circ.evalNat x coutW = (rippleAdd (sa x) (sb x) (scin x)).2

def cRippleAdd {nIn m : ℕ} (c : WireCirc nIn)
    {sa sb : (Fin nIn → Bool) → Fin m → Bool} {scin : (Fin nIn → Bool) → Bool}
    (wa wb : Fin m → ℕ) (wcin : ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates)
    (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hwcin : wcin < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i)
    (hsb : ∀ x i, c.evalNat x (wb i) = sb x i)
    (hscin : ∀ x, c.evalNat x wcin = scin x) :
    CRipple c sa sb scin (5 * m) := by
  induction m generalizing c with
  | zero =>
      exact
        { circ := c
          sumW := Fin.elim0
          coutW := wcin
          ext := WireCirc.Extends.refl c
          hbound := by simp
          hsumW := fun i => Fin.elim0 i
          hcoutW := hwcin
          hsumEval := fun _ i => Fin.elim0 i
          hcoutEval := hscin }
  | succ m ih =>
      let prev := ih c (fun i => wa i.castSucc) (fun i => wb i.castSucc)
        (fun i => hwa i.castSucc) (fun i => hwb i.castSucc) hwcin
        (fun x i => hsa x i.castSucc) (fun x i => hsb x i.castSucc) hscin
      let aL := wa (Fin.last m)
      let bL := wb (Fin.last m)
      have haL : aL < nIn + 1 + prev.circ.numGates := by
        have := hwa (Fin.last m); have := prev.ext.1; omega
      have hbL : bL < nIn + 1 + prev.circ.numGates := by
        have := hwb (Fin.last m); have := prev.ext.1; omega
      let g_ab := cGate prev.circ aL bL haL hbL
        (fun x => by rw [prev.ext.2 x aL (hwa (Fin.last m)), hsa x (Fin.last m)])
        (fun x => by rw [prev.ext.2 x bL (hwb (Fin.last m)), hsb x (Fin.last m)]) xor
      let g_sum := cGate g_ab.circ g_ab.wire prev.coutW g_ab.hwire
        (by have := prev.hcoutW; have := g_ab.ext.1; omega)
        g_ab.heval (fun x => by rw [g_ab.ext.2 x prev.coutW prev.hcoutW, prev.hcoutEval x]) xor
      let g_c1 := cGate g_sum.circ aL bL
        (by have := g_ab.ext.1; have := g_sum.ext.1; omega)
        (by have := g_ab.ext.1; have := g_sum.ext.1; omega)
        (fun x => by
          rw [(prev.ext.trans (g_ab.ext.trans g_sum.ext)).2 x aL (hwa (Fin.last m)), hsa x (Fin.last m)])
        (fun x => by
          rw [(prev.ext.trans (g_ab.ext.trans g_sum.ext)).2 x bL (hwb (Fin.last m)), hsb x (Fin.last m)])
        (fun u v => u && v)
      let g_c2 := cGate g_c1.circ g_ab.wire prev.coutW
        (by have := g_ab.hwire; have := g_sum.ext.1; have := g_c1.ext.1; omega)
        (by have := prev.hcoutW; have := g_ab.ext.1; have := g_sum.ext.1; have := g_c1.ext.1; omega)
        (fun x => by rw [(g_sum.ext.trans g_c1.ext).2 x g_ab.wire g_ab.hwire, g_ab.heval x])
        (fun x => by
          rw [(g_ab.ext.trans (g_sum.ext.trans g_c1.ext)).2 x prev.coutW prev.hcoutW, prev.hcoutEval x])
        (fun u v => u && v)
      let g_cout := cGate g_c2.circ g_c1.wire g_c2.wire
        (by have := g_c1.hwire; have := g_c2.ext.1; omega) g_c2.hwire
        (fun x => by rw [g_c2.ext.2 x g_c1.wire g_c1.hwire, g_c1.heval x])
        g_c2.heval (fun u v => u || v)
      have hext_step : prev.circ.Extends g_cout.circ :=
        g_ab.ext.trans (g_sum.ext.trans (g_c1.ext.trans (g_c2.ext.trans g_cout.ext)))
      refine
        { circ := g_cout.circ
          sumW := Fin.snoc prev.sumW g_sum.wire
          coutW := g_cout.wire
          ext := prev.ext.trans hext_step
          hbound := by
            have := prev.hbound; have := g_ab.hbound; have := g_sum.hbound
            have := g_c1.hbound; have := g_c2.hbound; have := g_cout.hbound
            omega
          hsumW := fun i => ?_
          hcoutW := g_cout.hwire
          hsumEval := fun x i => ?_
          hcoutEval := fun x => g_cout.heval x }
      · refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          have := g_sum.hwire; have := g_c1.ext.1; have := g_c2.ext.1; have := g_cout.ext.1; omega
        · intro j
          simp only [Fin.snoc_castSucc]
          have := prev.hsumW j; have := hext_step.1; omega
      · refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last, rippleAdd]
          rw [(g_c1.ext.trans (g_c2.ext.trans g_cout.ext)).2 x g_sum.wire g_sum.hwire, g_sum.heval x]
        · intro j
          simp only [Fin.snoc_castSucc, rippleAdd]
          rw [hext_step.2 x (prev.sumW j) (prev.hsumW j), prev.hsumEval x j]

/-- `m`-bit unsigned comparison `bitsToNat a < bitsToNat b` in `6 * m + 2` gates. -/
def cLtVec {nIn m : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → Fin m → Bool}
    (wa wb : Fin m → ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CBit c (fun x => decide (bitsToNat (sa x) < bitsToNat (sb x))) (6 * m + 2) :=
  let nb := cNotVec c wb hwb hsb
  let c1 := cConst nb.circ true
  let add := cRippleAdd c1.circ wa nb.wires c1.wire
    (fun i => by have := hwa i; have := nb.ext.1; have := c1.ext.1; omega)
    (fun i => by have := nb.hwires i; have := c1.ext.1; omega)
    c1.hwire
    (fun x i => by rw [(nb.ext.trans c1.ext).2 x (wa i) (hwa i), hsa x i])
    (fun x i => by rw [c1.ext.2 x (nb.wires i) (nb.hwires i), nb.heval x i])
    c1.heval
  let res := cGate add.circ add.coutW nIn add.hcoutW (by omega)
    add.hcoutEval (fun x => add.circ.evalNat_false x) (fun b _ => !b)
  { circ := res.circ
    wire := res.wire
    ext := nb.ext.trans (c1.ext.trans (add.ext.trans res.ext))
    hbound := by
      have := nb.hbound; have := c1.hbound; have := add.hbound; have := res.hbound; omega
    hwire := res.hwire
    heval := fun x => by
      rw [res.heval x]
      exact rippleAdd_lt_iff (sa x) (sb x) }

/-- `w`-bit shift-left `(a <<< b.toNat)` in `w * (4 * w + 2)` gates. -/
def cShlVec {nIn w : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → Fin w → Bool}
    (wa wb : Fin w → ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CVec c w (fun x j =>
      ((BitVec.ofNat w (bitsToNat (sa x))) <<< (bitsToNat (sb x))).getLsbD j.1)
      (w * (4 * w + 2)) :=
  -- First compute `eqS s = decide (bitsToNat (sb x) = s)` for each `s : Fin w`
  let eqS := cBuildVec c w (2 * w + 1)
    (fun x s => decide (sb x = fun k : Fin w => s.1.testBit k.1))
    (fun s c' hext =>
      cEqConst c' wb (fun k : Fin w => s.1.testBit k.1)
        (fun i => by have := hwb i; have := hext.1; omega)
        (fun x i => by rw [hext.2 x (wb i) (hwb i), hsb x i]))
  -- For each output bit `j : Fin w`, compute `⋁_{s : Fin w} (s ≤ j ∧ eqS s ∧ sa (j - s))`
  let out := cBuildVec eqS.circ w (2 * w + 1)
    (fun x j =>
      ((BitVec.ofNat w (bitsToNat (sa x))) <<< (bitsToNat (sb x))).getLsbD j.1)
    (fun j c' hext =>
      let terms := cBuildVec c' w 1
        (fun x s =>
          if hle : s.1 ≤ j.1 then
            decide (sb x = fun k : Fin w => s.1.testBit k.1) && sa x ⟨j.1 - s.1, by omega⟩
          else false)
        (fun s c'' hext' =>
          if hle : s.1 ≤ j.1 then
            let g := cGate c'' (eqS.wires s) (wa ⟨j.1 - s.1, by omega⟩)
              (by have := eqS.hwires s; have := hext.1; have := hext'.1; omega)
              (by have := hwa ⟨j.1 - s.1, by omega⟩; have := eqS.ext.1; have := hext.1; have := hext'.1; omega)
              (fun x => by rw [(hext.trans hext').2 x _ (eqS.hwires s), eqS.heval x s])
              (fun x => by rw [(eqS.ext.trans (hext.trans hext')).2 x _ (hwa _), hsa x _])
              (fun u v => u && v)
            { circ := g.circ
              wire := g.wire
              ext := g.ext
              hbound := g.hbound
              hwire := g.hwire
              heval := fun x => by rw [g.heval x, dif_pos hle] }
          else
            { circ := c''
              wire := nIn
              ext := WireCirc.Extends.refl c''
              hbound := Nat.le_succ _
              hwire := by omega
              heval := fun x => by rw [c''.evalNat_false, dif_neg hle] })
      let anyT := cAnyFin terms.circ terms.wires terms.hwires terms.heval
      { circ := anyT.circ
        wire := anyT.wire
        ext := terms.ext.trans anyT.ext
        hbound := by have := terms.hbound; have := anyT.hbound; omega
        hwire := anyT.hwire
        heval := fun x => by
          rw [anyT.heval x, BitVec.getLsbD_shiftLeft]
          by_cases hlt : bitsToNat (sb x) < w
          · have heqS : ∀ s : Fin w,
                (sb x = fun k : Fin w => s.1.testBit k.1) ↔ s.1 = bitsToNat (sb x) := by
              intro s
              constructor
              · intro h
                have h1 : bitsToNat (sb x) = bitsToNat (fun k : Fin w => s.1.testBit k.1) :=
                  congrArg bitsToNat h
                rw [bitsToNat_of_testBit s.1 (lt_trans s.2 Nat.lt_two_pow_self)] at h1
                exact h1.symm
              · intro h; funext k
                rw [h, bitsToNat_testBit, dif_pos k.2]
            by_cases hle : bitsToNat (sb x) ≤ j.1
            · have hnotlt : ¬ (j.1 < bitsToNat (sb x)) := by omega
              rw [decide_eq_true j.2, decide_eq_false hnotlt, Bool.not_false, Bool.true_and,
                Bool.true_and, bitVec_ofNat_bitsToNat_getLsbD _ ⟨j.1 - bitsToNat (sb x), by omega⟩]
              by_cases hb : sa x ⟨j.1 - bitsToNat (sb x), by omega⟩ = true
              · rw [hb, decide_eq_true]
                refine ⟨⟨bitsToNat (sb x), hlt⟩, ?_⟩
                rw [dif_pos hle, decide_eq_true ((heqS _).mpr rfl), hb]; rfl
              · have hbf : sa x ⟨j.1 - bitsToNat (sb x), by omega⟩ = false := by
                  cases h : sa x ⟨j.1 - bitsToNat (sb x), by omega⟩ <;> simp_all
                rw [hbf, decide_eq_false]
                rintro ⟨s, hs⟩
                split_ifs at hs with hsle
                rw [Bool.and_eq_true, decide_eq_true_eq] at hs
                have hsv : s.1 = bitsToNat (sb x) := (heqS s).mp hs.1
                have hsub : (⟨j.1 - s.1, by omega⟩ : Fin w) =
                    ⟨j.1 - bitsToNat (sb x), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hsub, hbf] at hs
                exact Bool.noConfusion hs.2
            · have hltj : j.1 < bitsToNat (sb x) := by omega
              rw [decide_eq_true hltj, Bool.not_true, Bool.and_false, Bool.false_and,
                decide_eq_false]
              rintro ⟨s, hs⟩
              split_ifs at hs with hsle
              rw [Bool.and_eq_true, decide_eq_true_eq] at hs
              have hsv : s.1 = bitsToNat (sb x) := (heqS s).mp hs.1
              omega
          · have hltj : j.1 < bitsToNat (sb x) := by have := j.2; omega
            rw [decide_eq_true hltj, Bool.not_true, Bool.and_false, Bool.false_and,
              decide_eq_false]
            rintro ⟨s, hs⟩
            split_ifs at hs with hsle
            rw [Bool.and_eq_true, decide_eq_true_eq] at hs
            have h1 : bitsToNat (sb x) = bitsToNat (fun k : Fin w => s.1.testBit k.1) :=
              congrArg bitsToNat hs.1
            rw [bitsToNat_of_testBit s.1 (lt_trans s.2 Nat.lt_two_pow_self)] at h1
            have := s.2; omega })
  { circ := out.circ
    wires := out.wires
    ext := eqS.ext.trans out.ext
    hbound := by have := eqS.hbound; have := out.hbound; nlinarith
    hwires := out.hwires
    heval := out.heval }

/-- `w`-bit logical shift-right `(a >>> b.toNat)` in `w * (4 * w + 2)` gates. -/
def cShrVec {nIn w : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → Fin w → Bool}
    (wa wb : Fin w → ℕ)
    (hwa : ∀ i, wa i < nIn + 1 + c.numGates) (hwb : ∀ i, wb i < nIn + 1 + c.numGates)
    (hsa : ∀ x i, c.evalNat x (wa i) = sa x i) (hsb : ∀ x i, c.evalNat x (wb i) = sb x i) :
    CVec c w (fun x j =>
      ((BitVec.ofNat w (bitsToNat (sa x))) >>> (bitsToNat (sb x))).getLsbD j.1)
      (w * (4 * w + 2)) :=
  let eqS := cBuildVec c w (2 * w + 1)
    (fun x s => decide (sb x = fun k : Fin w => s.1.testBit k.1))
    (fun s c' hext =>
      cEqConst c' wb (fun k : Fin w => s.1.testBit k.1)
        (fun i => by have := hwb i; have := hext.1; omega)
        (fun x i => by rw [hext.2 x (wb i) (hwb i), hsb x i]))
  let out := cBuildVec eqS.circ w (2 * w + 1)
    (fun x j =>
      ((BitVec.ofNat w (bitsToNat (sa x))) >>> (bitsToNat (sb x))).getLsbD j.1)
    (fun j c' hext =>
      let terms := cBuildVec c' w 1
        (fun x s =>
          if hlt : j.1 + s.1 < w then
            decide (sb x = fun k : Fin w => s.1.testBit k.1) && sa x ⟨j.1 + s.1, hlt⟩
          else false)
        (fun s c'' hext' =>
          if hlt : j.1 + s.1 < w then
            let g := cGate c'' (eqS.wires s) (wa ⟨j.1 + s.1, hlt⟩)
              (by have := eqS.hwires s; have := hext.1; have := hext'.1; omega)
              (by have := hwa ⟨j.1 + s.1, hlt⟩; have := eqS.ext.1; have := hext.1; have := hext'.1; omega)
              (fun x => by rw [(hext.trans hext').2 x _ (eqS.hwires s), eqS.heval x s])
              (fun x => by rw [(eqS.ext.trans (hext.trans hext')).2 x _ (hwa _), hsa x _])
              (fun u v => u && v)
            { circ := g.circ
              wire := g.wire
              ext := g.ext
              hbound := g.hbound
              hwire := g.hwire
              heval := fun x => by rw [g.heval x, dif_pos hlt] }
          else
            { circ := c''
              wire := nIn
              ext := WireCirc.Extends.refl c''
              hbound := Nat.le_succ _
              hwire := by omega
              heval := fun x => by rw [c''.evalNat_false, dif_neg hlt] })
      let anyT := cAnyFin terms.circ terms.wires terms.hwires terms.heval
      { circ := anyT.circ
        wire := anyT.wire
        ext := terms.ext.trans anyT.ext
        hbound := by have := terms.hbound; have := anyT.hbound; omega
        hwire := anyT.hwire
        heval := fun x => by
          rw [anyT.heval x, BitVec.getLsbD_ushiftRight]
          by_cases hlt : j.1 + bitsToNat (sb x) < w
          · have hbw : bitsToNat (sb x) < w := by omega
            have heqS : ∀ s : Fin w,
                (sb x = fun k : Fin w => s.1.testBit k.1) ↔ s.1 = bitsToNat (sb x) := by
              intro s
              constructor
              · intro h
                have h1 : bitsToNat (sb x) = bitsToNat (fun k : Fin w => s.1.testBit k.1) :=
                  congrArg bitsToNat h
                rw [bitsToNat_of_testBit s.1 (lt_trans s.2 Nat.lt_two_pow_self)] at h1
                exact h1.symm
              · intro h; funext k
                rw [h, bitsToNat_testBit, dif_pos k.2]
            have hcomm : bitsToNat (sb x) + j.1 = j.1 + bitsToNat (sb x) := add_comm _ _
            rw [hcomm, bitVec_ofNat_bitsToNat_getLsbD _ ⟨j.1 + bitsToNat (sb x), hlt⟩]
            by_cases hb : sa x ⟨j.1 + bitsToNat (sb x), hlt⟩ = true
            · rw [hb, decide_eq_true]
              refine ⟨⟨bitsToNat (sb x), hbw⟩, ?_⟩
              rw [dif_pos hlt, decide_eq_true ((heqS _).mpr rfl), hb]; rfl
            · have hbf : sa x ⟨j.1 + bitsToNat (sb x), hlt⟩ = false := by
                cases h : sa x ⟨j.1 + bitsToNat (sb x), hlt⟩ <;> simp_all
              rw [hbf, decide_eq_false]
              rintro ⟨s, hs⟩
              split_ifs at hs with hslt
              rw [Bool.and_eq_true, decide_eq_true_eq] at hs
              have hsv : s.1 = bitsToNat (sb x) := (heqS s).mp hs.1
              have hadd : (⟨j.1 + s.1, hslt⟩ : Fin w) =
                  ⟨j.1 + bitsToNat (sb x), hlt⟩ := Fin.ext (by dsimp; omega)
              rw [hadd, hbf] at hs
              exact Bool.noConfusion hs.2
          · have hge : w ≤ bitsToNat (sb x) + j.1 := by omega
            have hfalse : (BitVec.ofNat w (bitsToNat (sa x))).getLsbD (bitsToNat (sb x) + j.1) = false :=
              Nat.testBit_lt_two_pow
                (lt_of_lt_of_le (BitVec.ofNat w (bitsToNat (sa x))).isLt
                  (Nat.pow_le_pow_right (by norm_num) hge))
            rw [hfalse, decide_eq_false]
            rintro ⟨s, hs⟩
            split_ifs at hs with hslt
            rw [Bool.and_eq_true, decide_eq_true_eq] at hs
            have h1 : bitsToNat (sb x) = bitsToNat (fun k : Fin w => s.1.testBit k.1) :=
              congrArg bitsToNat hs.1
            rw [bitsToNat_of_testBit s.1 (lt_trans s.2 Nat.lt_two_pow_self)] at h1
            omega })
  { circ := out.circ
    wires := out.wires
    ext := eqS.ext.trans out.ext
    hbound := by have := eqS.hbound; have := out.hbound; nlinarith
    hwires := out.hwires
    heval := out.heval }

/-- Binary multiplexer tree of depth `d`: selects leaf `bitsToNat sel` from `2^d` wires in `≤ 3 * 2^d` gates. -/
def cMuxTree {nIn : ℕ} (d : ℕ) (c : WireCirc nIn)
    {sel : (Fin nIn → Bool) → Fin d → Bool}
    {leaves : (Fin nIn → Bool) → Fin (2 ^ d) → Bool}
    (wSel : Fin d → ℕ) (wLeaf : Fin (2 ^ d) → ℕ)
    (hSel : ∀ i, wSel i < nIn + 1 + c.numGates)
    (hLeaf : ∀ k, wLeaf k < nIn + 1 + c.numGates)
    (hsSel : ∀ x i, c.evalNat x (wSel i) = sel x i)
    (hsLeaf : ∀ x k, c.evalNat x (wLeaf k) = leaves x k) :
    CBit c (fun x => leaves x ⟨bitsToNat (sel x), bitsToNat_lt _⟩) (3 * (2 ^ d - 1)) := by
  induction d generalizing c with
  | zero =>
      exact
        { circ := c
          wire := wLeaf 0
          ext := WireCirc.Extends.refl c
          hbound := by simp
          hwire := hLeaf 0
          heval := fun x => by
            rw [hsLeaf x 0]
            congr 1 }
  | succ d ih =>
      let lo := ih c (fun i => wSel i.castSucc)
        (fun k => wLeaf ⟨k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (fun i => hSel i.castSucc) (fun k => hLeaf _)
        (fun x i => hsSel x i.castSucc) (fun x k => hsLeaf x _)
      let hi := ih lo.circ (fun i => wSel i.castSucc)
        (fun k => wLeaf ⟨k.1 + 2 ^ d, by have := k.2; rw [pow_succ]; omega⟩)
        (fun i => by have := hSel i.castSucc; have := lo.ext.1; omega)
        (fun k => by have := hLeaf ⟨k.1 + 2 ^ d, by have := k.2; rw [pow_succ]; omega⟩; have := lo.ext.1; omega)
        (fun x i => by rw [lo.ext.2 x _ (hSel i.castSucc), hsSel x i.castSucc])
        (fun x k => by rw [lo.ext.2 x _ (hLeaf _), hsLeaf x _])
      let top := cMux hi.circ (wSel (Fin.last d)) lo.wire hi.wire
        (by have := hSel (Fin.last d); have := lo.ext.1; have := hi.ext.1; omega)
        (by have := lo.hwire; have := hi.ext.1; omega) hi.hwire
        (fun x => by rw [(lo.ext.trans hi.ext).2 x _ (hSel (Fin.last d)), hsSel x (Fin.last d)])
        (fun x => by rw [hi.ext.2 x lo.wire lo.hwire, lo.heval x])
        hi.heval
      exact
        { circ := top.circ
          wire := top.wire
          ext := lo.ext.trans (hi.ext.trans top.ext)
          hbound := by
            have := lo.hbound; have := hi.hbound; have := top.hbound
            have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
            have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
            omega
          hwire := top.hwire
          heval := fun x => by
            rw [top.heval x]
            have hsplit : bitsToNat (sel x) =
                bitsToNat (fun i : Fin d => sel x i.castSucc) +
                if sel x (Fin.last d) then 2 ^ d else 0 := by
              unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
            cases hb : sel x (Fin.last d)
            · rw [hb] at hsplit
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsplit
              simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1; exact Fin.ext hsplit.symm
            · rw [hb] at hsplit
              simp only [↓reduceIte] at hsplit ⊢
              congr 1; exact Fin.ext hsplit.symm }


private lemma pow_clog_le_two_mul (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self (b := 2) (hb := by norm_num) (x := n) (hx := by omega)
    have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega


/-! ## Section 5: Clamped Word-RAM Semantics & Single-Step RAM Circuit -/

/-- Clamped CPU state (without memory) with `pc ∈ Fin (prog.length + 1)`. -/
structure CPUState (prog : RAMProgram) (w : ℕ) where
  pc : Fin (prog.length + 1)
  regs : Fin 8 → BitVec w
  halted : Bool
  accepted : Bool

/-- Output of one step of the clamped CPU given `coin` and memory read value `readVal`. -/
structure CPUStepRes (prog : RAMProgram) (w : ℕ) where
  next : CPUState prog w
  coinUsed : Bool
  memAct : Bool
  memWr : Bool
  isLoadMem : Bool
  memAddr : BitVec w
  memVal : BitVec w

def cpuOfRAM (prog : RAMProgram) {w : ℕ} (st : RAMState w) : CPUState prog w where
  pc := ⟨min st.pc prog.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  regs := st.regs
  halted := st.halted
  accepted := st.accepted

def cpuInit (prog : RAMProgram) (w : ℕ) : CPUState prog w where
  pc := ⟨0, Nat.zero_lt_succ _⟩
  regs := fun _ => 0
  halted := false
  accepted := false

lemma cpuOfRAM_init (prog : RAMProgram) (w : ℕ) (D : ℕ → BitVec w) :
    cpuOfRAM prog (RAMState.init w D) = cpuInit prog w := by
  simp [cpuOfRAM, cpuInit, RAMState.init]

/-- Pure single-step transition of `CPUState` given `coin` and `readVal`. -/
def cpuStep (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (coin : Bool)
    (readVal : BitVec w) : CPUStepRes prog w :=
  if s.halted then
    { next := s, coinUsed := false, memAct := false, memWr := false,
      isLoadMem := false, memAddr := 0, memVal := 0 }
  else if hpc : s.pc.1 < prog.length then
    match prog[s.pc.1]'hpc with
    | .loadImm d val =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (BitVec.ofNat w val) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .loadMem d a =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d readVal }
        coinUsed := false, memAct := true, memWr := false,
        isLoadMem := true, memAddr := s.regs a, memVal := readVal }
    | .storeMem a src =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩ }
        coinUsed := false, memAct := true, memWr := true,
        isLoadMem := false, memAddr := s.regs a, memVal := s.regs src }
    | .add d a b =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (s.regs a + s.regs b) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .sub d a b =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (s.regs a - s.regs b) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .xor d a b =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (s.regs a ^^^ s.regs b) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .shl d a b =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (s.regs a <<< (s.regs b).toNat) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .shr d a b =>
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d (s.regs a >>> (s.regs b).toNat) }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .branchLt a b tgt =>
      let nextPc : Fin (prog.length + 1) :=
        if (s.regs a).toNat < (s.regs b).toNat then
          ⟨min tgt prog.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        else ⟨s.pc.1 + 1, by omega⟩
      { next := { s with pc := nextPc }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .guessBit d =>
      let v : BitVec w := if coin then BitVec.ofNat w 1 else 0
      { next := { s with pc := ⟨s.pc.1 + 1, by omega⟩,
                         regs := Function.update s.regs d v }
        coinUsed := true, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .haltAccept =>
      { next := { s with halted := true, accepted := true }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
    | .haltReject =>
      { next := { s with halted := true, accepted := false }
        coinUsed := false, memAct := false, memWr := false,
        isLoadMem := false, memAddr := 0, memVal := 0 }
  else
    { next := { s with halted := true, accepted := false }
      coinUsed := false, memAct := false, memWr := false,
      isLoadMem := false, memAddr := 0, memVal := 0 }

/-- Instruction field extractors for circuit decoding. -/
def instrRegA : RAMInstr → Option (Fin 8)
  | .loadMem _ a | .storeMem a _ | .add _ a _ | .sub _ a _
  | .xor _ a _ | .shl _ a _ | .shr _ a _ | .branchLt a _ _ => some a
  | _ => none

def instrRegB : RAMInstr → Option (Fin 8)
  | .storeMem _ b | .add _ _ b | .sub _ _ b
  | .xor _ _ b | .shl _ _ b | .shr _ _ b | .branchLt _ b _ => some b
  | _ => none

def instrDst : RAMInstr → Option (Fin 8)
  | .loadImm d _ | .loadMem d _ | .add d _ _ | .sub d _ _
  | .xor d _ _ | .shl d _ _ | .shr d _ _ | .guessBit d => some d
  | _ => none

def instrTag : RAMInstr → Fin 12
  | .loadImm _ _ => 0
  | .loadMem _ _ => 1
  | .storeMem _ _ => 2
  | .add _ _ _ => 3
  | .sub _ _ _ => 4
  | .xor _ _ _ => 5
  | .shl _ _ _ => 6
  | .shr _ _ _ => 7
  | .branchLt _ _ _ => 8
  | .guessBit _ => 9
  | .haltAccept => 10
  | .haltReject => 11

def instrImmBit (j : ℕ) : RAMInstr → Bool
  | .loadImm _ val => val.testBit j
  | _ => false

def cpuValA (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) : BitVec w :=
  if h : s.pc.1 < prog.length then
    match instrRegA (prog[s.pc.1]'h) with
    | some r => s.regs r
    | none => 0
  else 0

def cpuValB (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) : BitVec w :=
  if h : s.pc.1 < prog.length then
    match instrRegB (prog[s.pc.1]'h) with
    | some r => s.regs r
    | none => 0
  else 0

/-- Exact bridge between `cpuStep` and `ramStep`. -/
lemma cpuStep_eq_ramStep (prog : RAMProgram) {w : ℕ} (st : RAMState w) (coin : Bool)
    (readVal : BitVec w)
    (hread : (cpuStep prog (cpuOfRAM prog st) coin readVal).isLoadMem = true →
      readVal = st.mem (cpuValA prog (cpuOfRAM prog st)).toNat) :
    let res := cpuStep prog (cpuOfRAM prog st) coin readVal
    res.next = cpuOfRAM prog (ramStep prog st coin).1 ∧
    res.coinUsed = (ramStep prog st coin).2 ∧
    (ramStep prog st coin).1.mem =
      if res.memAct && res.memWr then
        Function.update st.mem res.memAddr.toNat res.memVal
      else st.mem := by
  dsimp only
  by_cases hh : st.halted = true
  · unfold ramStep cpuStep cpuOfRAM; simp [hh]
  · have hhf : st.halted = false := by cases h : st.halted <;> simp_all
    by_cases hpc : st.pc < prog.length
    · have hmin : min st.pc prog.length = st.pc := Nat.min_eq_left (le_of_lt hpc)
      have hget : prog[st.pc]? = some (prog[st.pc]'hpc) := List.getElem?_eq_getElem hpc
      have hcpu : cpuOfRAM prog st =
          ⟨⟨st.pc, Nat.lt_succ_of_le (le_of_lt hpc)⟩, st.regs, false, st.accepted⟩ := by
        unfold cpuOfRAM; congr 1
        exact Fin.ext hmin
      rw [hcpu] at hread ⊢
      have hvalA : cpuValA prog ⟨⟨st.pc, Nat.lt_succ_of_le (le_of_lt hpc)⟩,
          st.regs, false, st.accepted⟩ =
          match instrRegA (prog[st.pc]'hpc) with
          | some r => st.regs r
          | none => 0 := by
        unfold cpuValA; simp [hpc]
      rw [hvalA] at hread
      unfold ramStep
      unfold cpuStep at hread ⊢
      simp only [hhf, Bool.false_eq_true, ↓reduceIte, hget, hpc, ↓reduceDIte] at hread ⊢
      generalize prog[st.pc]'hpc = instr at hread ⊢
      cases instr with
      | loadImm d val => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | loadMem d a =>
          have hr : readVal = st.mem (st.regs a).toNat := by
            simpa [instrRegA] using hread rfl
          simp [cpuOfRAM, hr, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | storeMem a src => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | add d a b => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | sub d a b => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | xor d a b => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | shl d a b => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | shr d a b => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | branchLt a b tgt =>
          dsimp only
          by_cases hlt : (st.regs a).toNat < (st.regs b).toNat
          · simp [cpuOfRAM, hlt]
          · simp [cpuOfRAM, hlt, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | guessBit d => simp [cpuOfRAM, Nat.min_eq_left (Nat.succ_le_of_lt hpc)]
      | haltAccept => simp [cpuOfRAM, hmin]
      | haltReject => simp [cpuOfRAM, hmin]
    · have hmin : min st.pc prog.length = prog.length := Nat.min_eq_right (Nat.not_lt.mp hpc)
      have hget : prog[st.pc]? = none := List.getElem?_eq_none (Nat.not_lt.mp hpc)
      unfold ramStep cpuStep cpuOfRAM
      simp [hhf, hget, hmin]

/-! ### Pure Boolean algebraic identities for `cpuStep` (fast elaboration, zero circuit context) -/

def uncondTarget (prog : RAMProgram) (k : Fin (prog.length + 1)) : Option (Fin (prog.length + 1)) :=
  if h : k.1 < prog.length then
    match prog[k.1]'h with
    | .branchLt _ _ _ => none
    | .haltAccept | .haltReject => some k
    | _ => some ⟨k.1 + 1, by omega⟩
  else some k

def brNotTakenTarget (prog : RAMProgram) (k : Fin (prog.length + 1)) : Option (Fin (prog.length + 1)) :=
  if h : k.1 < prog.length then
    match prog[k.1]'h with
    | .branchLt _ _ _ => some ⟨k.1 + 1, by omega⟩
    | _ => none
  else none

def brTakenTarget (prog : RAMProgram) (k : Fin (prog.length + 1)) : Option (Fin (prog.length + 1)) :=
  if h : k.1 < prog.length then
    match prog[k.1]'h with
    | .branchLt _ _ tgt => some ⟨min tgt prog.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    | _ => none
  else none

def cpuOpFlag (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (t : Fin 12) : Bool :=
  if h : s.pc.1 < prog.length then decide (instrTag (prog[s.pc.1]'h) = t) else false

def cpuDstOH (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (r : Fin 8) : Bool :=
  if h : s.pc.1 < prog.length then decide (instrDst (prog[s.pc.1]'h) = some r) else false

def cpuImmBit (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (j : ℕ) : Bool :=
  if h : s.pc.1 < prog.length then instrImmBit j (prog[s.pc.1]'h) else false

def cpuWriteValBit (prog : RAMProgram) {w : ℕ} (s : CPUState prog w)
    (coin : Bool) (readVal : BitVec w) (j : Fin w) : Bool :=
  let a := cpuValA prog s
  let b := cpuValB prog s
  (cpuOpFlag prog s 0 && cpuImmBit prog s j.1) ||
  (cpuOpFlag prog s 1 && readVal.getLsbD j.1) ||
  (cpuOpFlag prog s 3 && (a + b).getLsbD j.1) ||
  (cpuOpFlag prog s 4 && (a - b).getLsbD j.1) ||
  (cpuOpFlag prog s 5 && (a ^^^ b).getLsbD j.1) ||
  (cpuOpFlag prog s 6 && (a <<< b.toNat).getLsbD j.1) ||
  (cpuOpFlag prog s 7 && (a >>> b.toNat).getLsbD j.1) ||
  (cpuOpFlag prog s 9 && (if j.1 = 0 then coin else false))

private lemma cpuValA_eq_any (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (j : Fin w) :
    (cpuValA prog s).getLsbD j.1 =
      decide (∃ r : Fin 8,
        (if h : s.pc.1 < prog.length then decide (instrRegA (prog[s.pc.1]'h) = some r) else false) = true ∧
        (s.regs r).getLsbD j.1 = true) := by
  unfold cpuValA
  split_ifs with hpc
  · cases hra : instrRegA (prog[s.pc.1]'hpc) with
    | none => simp
    | some r₀ =>
        cases hb : (s.regs r₀).getLsbD j.1
        · rw [decide_eq_false]; rintro ⟨r, h1, h2⟩
          rw [decide_eq_true_eq] at h1; cases h1; rw [hb] at h2; exact Bool.noConfusion h2
        · rw [decide_eq_true ⟨r₀, by simp, hb⟩]
  · simp

private lemma cpuValB_eq_any (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (j : Fin w) :
    (cpuValB prog s).getLsbD j.1 =
      decide (∃ r : Fin 8,
        (if h : s.pc.1 < prog.length then decide (instrRegB (prog[s.pc.1]'h) = some r) else false) = true ∧
        (s.regs r).getLsbD j.1 = true) := by
  unfold cpuValB
  split_ifs with hpc
  · cases hrb : instrRegB (prog[s.pc.1]'hpc) with
    | none => simp
    | some r₀ =>
        cases hb : (s.regs r₀).getLsbD j.1
        · rw [decide_eq_false]; rintro ⟨r, h1, h2⟩
          rw [decide_eq_true_eq] at h1; cases h1; rw [hb] at h2; exact Bool.noConfusion h2
        · rw [decide_eq_true ⟨r₀, by simp, hb⟩]
  · simp

private lemma cpuStep_nextRegs_eq (prog : RAMProgram) {w : ℕ} (s : CPUState prog w)
    (coin : Bool) (readVal : BitVec w) (r : Fin 8) (j : Fin w) :
    ((cpuStep prog s coin readVal).next.regs r).getLsbD j.1 =
      if !s.halted && cpuDstOH prog s r then cpuWriteValBit prog s coin readVal j
      else (s.regs r).getLsbD j.1 := by
  unfold cpuStep cpuWriteValBit cpuDstOH cpuOpFlag cpuImmBit cpuValA cpuValB
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases hpc : s.pc.1 < prog.length
    · simp only [hpc, ↓reduceDIte]
      generalize prog[s.pc.1]'hpc = instr
      cases instr with
      | loadImm d val =>
          by_cases hr : d = r
          · subst hr
            dsimp only
            rw [Function.update_self, BitVec.getLsbD_ofNat, decide_eq_true j.2, Bool.true_and]
            simp [instrDst, instrTag, instrImmBit]
          · simp [instrDst, hr, Ne.symm hr]
      | loadMem d a =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag]
          · simp [instrDst, hr, Ne.symm hr]
      | storeMem a src => simp [instrDst]
      | add d a b =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag, instrRegA, instrRegB]
          · simp [instrDst, hr, Ne.symm hr]
      | sub d a b =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag, instrRegA, instrRegB]
          · simp [instrDst, hr, Ne.symm hr]
      | xor d a b =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag, instrRegA, instrRegB]
          · simp [instrDst, hr, Ne.symm hr]
      | shl d a b =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag, instrRegA, instrRegB]
          · simp [instrDst, hr, Ne.symm hr]
      | shr d a b =>
          by_cases hr : d = r
          · subst hr; simp [instrDst, instrTag, instrRegA, instrRegB]
          · simp [instrDst, hr, Ne.symm hr]
      | branchLt a b tgt => simp [instrDst]
      | guessBit d =>
          by_cases hr : d = r
          · subst hr
            dsimp only
            rw [Function.update_self]
            cases coin
            · simp [instrDst, instrTag]
            · simp only [↓reduceIte, instrDst, instrTag, decide_true, Bool.true_and]
              rw [BitVec.getLsbD_ofNat, decide_eq_true j.2, Bool.true_and]
              by_cases hj : j.1 = 0
              · rw [hj]; simp
              · rw [if_neg hj]
                have h2j : (1 : ℕ) < 2 ^ j.1 :=
                  lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2 ^ 1)
                    (Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hj))
                exact Nat.testBit_lt_two_pow h2j
          · simp [instrDst, hr, Ne.symm hr]
      | haltAccept => simp [instrDst]
      | haltReject => simp [instrDst]
    · simp [hpc]
  · simp

private lemma cpuStep_flags_eq (prog : RAMProgram) {w : ℕ} (s : CPUState prog w)
    (coin : Bool) (readVal : BitVec w) :
    (cpuStep prog s coin readVal).next.halted =
      ((s.halted || decide (Fin.last prog.length = s.pc)) ||
        (cpuOpFlag prog s 10 || cpuOpFlag prog s 11)) ∧
    (cpuStep prog s coin readVal).next.accepted =
      ((!s.halted && cpuOpFlag prog s 10) ||
        (!(!s.halted && (cpuOpFlag prog s 11 || decide (Fin.last prog.length = s.pc))) && s.accepted)) ∧
    (cpuStep prog s coin readVal).coinUsed = (!s.halted && cpuOpFlag prog s 9) ∧
    (cpuStep prog s coin readVal).isLoadMem = (!s.halted && cpuOpFlag prog s 1) ∧
    (cpuStep prog s coin readVal).memWr = (!s.halted && cpuOpFlag prog s 2) ∧
    (cpuStep prog s coin readVal).memAct =
      ((!s.halted && cpuOpFlag prog s 1) || (!s.halted && cpuOpFlag prog s 2)) := by
  unfold cpuStep cpuOpFlag
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false, Bool.true_and]
    by_cases hpc : s.pc.1 < prog.length
    · have hne : (Fin.last prog.length : Fin (prog.length + 1)) ≠ s.pc :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hpc, ↓reduceDIte, decide_eq_false hne, Bool.false_or, Bool.or_false]
      generalize prog[s.pc.1]'hpc = instr
      cases instr <;> simp [instrTag]
    · have heq : (Fin.last prog.length : Fin (prog.length + 1)) = s.pc :=
        Fin.ext (by have := s.pc.2; dsimp; omega)
      simp [hpc, heq]
  · simp [hh]

private lemma cpuStep_mem_eq (prog : RAMProgram) {w : ℕ} (s : CPUState prog w)
    (coin : Bool) (readVal : BitVec w) (j : Fin w) :
    (cpuStep prog s coin readVal).memAddr.getLsbD j.1 =
      (((!s.halted && cpuOpFlag prog s 1) || (!s.halted && cpuOpFlag prog s 2)) &&
        (cpuValA prog s).getLsbD j.1) ∧
    (cpuStep prog s coin readVal).memVal.getLsbD j.1 =
      (((!s.halted && cpuOpFlag prog s 2) && (cpuValB prog s).getLsbD j.1) ||
        ((!s.halted && cpuOpFlag prog s 1) && readVal.getLsbD j.1)) := by
  unfold cpuStep cpuOpFlag cpuValA cpuValB
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases hpc : s.pc.1 < prog.length
    · simp only [hpc, ↓reduceDIte]
      generalize prog[s.pc.1]'hpc = instr
      cases instr <;> simp [instrTag, instrRegA, instrRegB]
    · simp [hpc]
  · simp

private lemma cpuStep_nextPc_eq (prog : RAMProgram) {w : ℕ} (s : CPUState prog w)
    (coin : Bool) (readVal : BitVec w) (k' : Fin (prog.length + 1)) :
    decide (k' = (cpuStep prog s coin readVal).next.pc) =
      let lt := decide ((cpuValA prog s).toNat < (cpuValB prog s).toNat)
      ((s.halted && decide (k' = s.pc)) || (!s.halted && decide (uncondTarget prog s.pc = some k'))) ||
      (((!s.halted && !lt) && decide (brNotTakenTarget prog s.pc = some k')) ||
       ((!s.halted && lt) && decide (brTakenTarget prog s.pc = some k'))) := by
  dsimp only
  unfold cpuStep uncondTarget brNotTakenTarget brTakenTarget cpuValA cpuValB
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or,
      Bool.not_false, Bool.true_and]
    by_cases hpc : s.pc.1 < prog.length
    · simp only [hpc, ↓reduceDIte]
      generalize prog[s.pc.1]'hpc = instr
      cases instr with
      | branchLt a b tgt =>
          simp only [instrRegA, instrRegB, Option.some.injEq, reduceCtorEq, decide_false,
            Bool.false_or]
          by_cases hlt : (s.regs a).toNat < (s.regs b).toNat
          · simp [hlt, eq_comm]
          · simp [hlt, eq_comm]
      | _ => simp [eq_comm]
    · simp [hpc, eq_comm]
  · simp

/-! ### Variable-cost vector builder and filtered-OR helper -/

/-- Build an `m`-bit vector sequentially with per-index gate budget `cost i`. -/
def cBuildVecSum {nIn : ℕ} (c₀ : WireCirc nIn) (m : ℕ) (cost : Fin m → ℕ)
    (spec : (Fin nIn → Bool) → Fin m → Bool)
    (step : ∀ (i : Fin m) (c : WireCirc nIn), c₀.Extends c →
      CBit c (fun x => spec x i) (cost i)) :
    CVec c₀ m spec (∑ i : Fin m, cost i) := by
  induction m with
  | zero =>
      exact
        { circ := c₀, wires := Fin.elim0, ext := WireCirc.Extends.refl c₀
          hbound := by simp, hwires := fun i => Fin.elim0 i, heval := fun _ i => Fin.elim0 i }
  | succ m ih =>
      let prev := ih (fun i => cost i.castSucc) (fun x i => spec x i.castSucc)
        (fun i c h => step i.castSucc c h)
      let last := step (Fin.last m) prev.circ prev.ext
      refine
        { circ := last.circ, wires := Fin.snoc prev.wires last.wire
          ext := prev.ext.trans last.ext
          hbound := by
            have h1 := prev.hbound; have h2 := last.hbound
            rw [Fin.sum_univ_castSucc]; omega
          hwires := fun i => ?_, heval := fun x i => ?_ }
      · refine Fin.lastCases (by simp [Fin.snoc, last.hwire]) (fun j => ?_) i
        simp only [Fin.snoc_castSucc]; have := prev.hwires j; have := last.ext.1; omega
      · refine Fin.lastCases (by simp [Fin.snoc, last.heval]) (fun j => ?_) i
        simp only [Fin.snoc_castSucc]
        rw [last.ext.2 x (prev.wires j) (prev.hwires j), prev.heval x j]

/-- OR of all wires `w k` where `k ∈ l`, taking `l.length` gates. -/
def cOrSublist {nIn m : ℕ} (c : WireCirc nIn) {s : (Fin nIn → Bool) → Fin m → Bool}
    (w : Fin m → ℕ) (hw : ∀ k, w k < nIn + 1 + c.numGates)
    (hs : ∀ x k, c.evalNat x (w k) = s x k) (l : List (Fin m)) :
    CBit c (fun x => l.any (fun k => s x k)) l.length := by
  induction l generalizing c with
  | nil =>
      exact
        { circ := c, wire := nIn, ext := WireCirc.Extends.refl c
          hbound := le_rfl, hwire := by omega, heval := fun x => by rw [c.evalNat_false]; rfl }
  | cons k rest ih =>
      let r := ih c hw hs
      let g := cGate r.circ (w k) r.wire
        (by have := hw k; have := r.ext.1; omega) r.hwire
        (fun x => by rw [r.ext.2 x (w k) (hw k), hs x k])
        r.heval (fun a b => a || b)
      exact
        { circ := g.circ, wire := g.wire, ext := r.ext.trans g.ext
          hbound := by have := r.hbound; have := g.hbound; simp; omega
          hwire := g.hwire, heval := fun x => by rw [g.heval x]; rfl }

/-- OR over all `k : Fin m` satisfying `P k = true`, using `((List.finRange m).filter P).length` gates. -/
def cOrFilterFin {nIn m : ℕ} (c : WireCirc nIn) {s : (Fin nIn → Bool) → Fin m → Bool}
    (w : Fin m → ℕ) (hw : ∀ k, w k < nIn + 1 + c.numGates)
    (hs : ∀ x k, c.evalNat x (w k) = s x k) (P : Fin m → Bool) :
    CBit c (fun x => decide (∃ k : Fin m, P k = true ∧ s x k = true))
      ((List.finRange m).filter P).length :=
  let r := cOrSublist c w hw hs ((List.finRange m).filter P)
  { circ := r.circ, wire := r.wire, ext := r.ext, hbound := r.hbound, hwire := r.hwire
    heval := fun x => by
      rw [r.heval x]
      have hiff : (((List.finRange m).filter P).any (fun k => s x k) = true) ↔
          ∃ k : Fin m, P k = true ∧ s x k = true := by
        simp [List.any_eq_true, List.mem_finRange]
      by_cases h : ∃ k : Fin m, P k = true ∧ s x k = true
      · rw [decide_eq_true h, hiff.mpr h]
      · rw [decide_eq_false h]
        cases hval : ((List.finRange m).filter P).any (fun k => s x k)
        · rfl
        · exact absurd (hiff.mp hval) h }

lemma sum_filter_eq_some_le {α : Type} {r : ℕ} (l : List α) (f : α → Option (Fin r)) :
    ∑ b : Fin r, (l.filter (fun a => decide (f a = some b))).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      have hsplit : ∀ b : Fin r,
          (if decide (f a = some b) = true then a :: t.filter (fun a' => decide (f a' = some b))
           else t.filter (fun a' => decide (f a' = some b))).length =
          (if f a = some b then 1 else 0) + (t.filter (fun a' => decide (f a' = some b))).length := by
        intro b
        by_cases h : f a = some b <;> simp [h, add_comm]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ b : Fin r, if f a = some b then 1 else 0) ≤ 1 := by
        cases hfa : f a with
        | none => simp
        | some b₀ =>
            rw [Finset.sum_eq_single b₀]
            · simp
            · intro b _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ b₀) h
      omega

lemma exists_oneHot_eq {m : ℕ} (pc : Fin m) (P : Fin m → Bool) :
    decide (∃ k : Fin m, P k = true ∧ decide (k = pc) = true) = P pc := by
  cases h : P pc
  · rw [decide_eq_false]
    rintro ⟨k, hk1, hk2⟩
    rw [decide_eq_true_eq] at hk2
    subst hk2; rw [h] at hk1; exact Bool.noConfusion hk1
  · rw [decide_eq_true ⟨pc, h, decide_eq_true rfl⟩]

/-! ### Nonempty wrappers and modular single-step RAM circuit pieces -/

/-- `Nonempty` version of `cBuildVec` so intermediate circuit builders stay opaque to `whnf`. -/
lemma cBuildVec_ex {nIn : ℕ} (c₀ : WireCirc nIn) (m : ℕ) (cost : ℕ)
    (spec : (Fin nIn → Bool) → Fin m → Bool)
    (step : ∀ (i : Fin m) (c : WireCirc nIn), c₀.Extends c →
      Nonempty (CBit c (fun x => spec x i) cost)) :
    Nonempty (CVec c₀ m spec (m * cost)) :=
  ⟨cBuildVec c₀ m cost spec (fun i c h => Classical.choice (step i c h))⟩

/-- `Nonempty` version of `cBuildVecSum` so intermediate circuit builders stay opaque to `whnf`. -/
lemma cBuildVecSum_ex {nIn : ℕ} (c₀ : WireCirc nIn) (m : ℕ) (cost : Fin m → ℕ)
    (spec : (Fin nIn → Bool) → Fin m → Bool)
    (step : ∀ (i : Fin m) (c : WireCirc nIn), c₀.Extends c →
      Nonempty (CBit c (fun x => spec x i) (cost i))) :
    Nonempty (CVec c₀ m spec (∑ i : Fin m, cost i)) :=
  ⟨cBuildVecSum c₀ m cost spec (fun i c h => Classical.choice (step i c h))⟩

/-- Select one of 8 `w`-bit registers using an 8-bit one-hot selector `selW` in `16 * w` gates. -/
lemma cSelectReg8_ex {nIn w : ℕ} (c : WireCirc nIn)
    {selS : (Fin nIn → Bool) → Fin 8 → Bool}
    {regsS : (Fin nIn → Bool) → Fin 8 → BitVec w}
    (selW : Fin 8 → ℕ) (regsW : Fin 8 → Fin w → ℕ)
    (hselW : ∀ r, selW r < nIn + 1 + c.numGates)
    (hregsW : ∀ r j, regsW r j < nIn + 1 + c.numGates)
    (hsel : ∀ x r, c.evalNat x (selW r) = selS x r)
    (hregs : ∀ x r j, c.evalNat x (regsW r j) = (regsS x r).getLsbD j.1) :
    Nonempty (CVec c w
      (fun x j => decide (∃ r : Fin 8, selS x r = true ∧ (regsS x r).getLsbD j.1 = true))
      (16 * w)) := by
  obtain ⟨out⟩ := cBuildVec_ex c w 16
    (fun x j => decide (∃ r : Fin 8, selS x r = true ∧ (regsS x r).getLsbD j.1 = true))
    (fun j c' hext => by
      obtain ⟨terms⟩ := cBuildVec_ex c' 8 1 (fun x r => selS x r && (regsS x r).getLsbD j.1)
        (fun r c'' hext' =>
          ⟨cGate c'' (selW r) (regsW r j)
            (by have := hselW r; have := hext.1; have := hext'.1; omega)
            (by have := hregsW r j; have := hext.1; have := hext'.1; omega)
            (fun x => by rw [(hext.trans hext').2 x _ (hselW r), hsel x r])
            (fun x => by rw [(hext.trans hext').2 x _ (hregsW r j), hregs x r j])
            (fun u v => u && v)⟩)
      obtain ⟨anyT⟩ : Nonempty _ := ⟨cAnyFin terms.circ terms.wires terms.hwires terms.heval⟩
      exact ⟨{
        circ := anyT.circ, wire := anyT.wire, ext := terms.ext.trans anyT.ext
        hbound := by have := terms.hbound; have := anyT.hbound; omega
        hwire := anyT.hwire
        heval := fun x => by
          rw [anyT.heval x]
          by_cases h : ∃ r : Fin 8, selS x r = true ∧ (regsS x r).getLsbD j.1 = true
          · rw [decide_eq_true h, decide_eq_true (by rcases h with ⟨r, h1, h2⟩; exact ⟨r, by simp [h1, h2]⟩)]
          · rw [decide_eq_false h, decide_eq_false (by
              rintro ⟨r, hr⟩; rw [Bool.and_eq_true] at hr; exact h ⟨r, hr⟩)] }⟩)
  exact ⟨{
    circ := out.circ, wires := out.wires, ext := out.ext
    hbound := by have := out.hbound; omega
    hwires := out.hwires, heval := out.heval }⟩

/-- Bundled outputs of `cRamDecode` (everything depending ONLY on `pc, regs`). -/
structure CRamDecode {nIn : ℕ} (prog : RAMProgram) (w : ℕ) (c₀ : WireCirc nIn)
    (sSpec : (Fin nIn → Bool) → CPUState prog w) where
  circ : WireCirc nIn
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + (10 * prog.length + (prog.length + 50) * w + 30)
  wValA : Fin w → ℕ
  wValB : Fin w → ℕ
  wDstOH : Fin 8 → ℕ
  wOpFlag : Fin 12 → ℕ
  wImmVal : Fin w → ℕ
  hwValA : ∀ j, wValA j < nIn + 1 + circ.numGates
  hwValB : ∀ j, wValB j < nIn + 1 + circ.numGates
  hwDstOH : ∀ r, wDstOH r < nIn + 1 + circ.numGates
  hwOpFlag : ∀ t, wOpFlag t < nIn + 1 + circ.numGates
  hwImmVal : ∀ j, wImmVal j < nIn + 1 + circ.numGates
  heValA : ∀ x j, circ.evalNat x (wValA j) = (cpuValA prog (sSpec x)).getLsbD j.1
  heValB : ∀ x j, circ.evalNat x (wValB j) = (cpuValB prog (sSpec x)).getLsbD j.1
  heDstOH : ∀ x r, circ.evalNat x (wDstOH r) = cpuDstOH prog (sSpec x) r
  heOpFlag : ∀ x t, circ.evalNat x (wOpFlag t) = cpuOpFlag prog (sSpec x) t
  heImmVal : ∀ x j, circ.evalNat x (wImmVal j) = cpuImmBit prog (sSpec x) j.1

/-- Decode instruction flags, operands `valA`, `valB`, destination one-hot, and immediate word. -/
lemma cRamDecode_ex {nIn : ℕ} (prog : RAMProgram) (w : ℕ) (c : WireCirc nIn)
    {sSpec : (Fin nIn → Bool) → CPUState prog w}
    (wPc : Fin (prog.length + 1) → ℕ) (wRegs : Fin 8 → Fin w → ℕ)
    (hwPc : ∀ k, wPc k < nIn + 1 + c.numGates)
    (hwRegs : ∀ r j, wRegs r j < nIn + 1 + c.numGates)
    (hsPc : ∀ x k, c.evalNat x (wPc k) = decide (k = (sSpec x).pc))
    (hsRegs : ∀ x r j, c.evalNat x (wRegs r j) = ((sSpec x).regs r).getLsbD j.1) :
    Nonempty (CRamDecode prog w c sSpec) := by
  let regAOf (k : Fin (prog.length + 1)) : Option (Fin 8) :=
    if h : k.1 < prog.length then instrRegA (prog[k.1]'h) else none
  let regBOf (k : Fin (prog.length + 1)) : Option (Fin 8) :=
    if h : k.1 < prog.length then instrRegB (prog[k.1]'h) else none
  let dstOf (k : Fin (prog.length + 1)) : Option (Fin 8) :=
    if h : k.1 < prog.length then instrDst (prog[k.1]'h) else none
  let tagOf (k : Fin (prog.length + 1)) : Option (Fin 12) :=
    if h : k.1 < prog.length then some (instrTag (prog[k.1]'h)) else none
  obtain ⟨selA⟩ := cBuildVecSum_ex c 8
    (fun r => ((List.finRange (prog.length + 1)).filter (fun k => decide (regAOf k = some r))).length)
    (fun x r => decide (regAOf (sSpec x).pc = some r))
    (fun r c' hext => by
      obtain ⟨b⟩ : Nonempty _ := ⟨cOrFilterFin c' wPc
        (fun k => by have := hwPc k; have := hext.1; omega)
        (fun x k => by rw [hext.2 x _ (hwPc k), hsPc x k])
        (fun k => decide (regAOf k = some r))⟩
      exact ⟨{
        circ := b.circ, wire := b.wire, ext := b.ext, hbound := b.hbound, hwire := b.hwire
        heval := fun x => by rw [b.heval x]; exact exists_oneHot_eq (sSpec x).pc _ }⟩)
  obtain ⟨selB⟩ := cBuildVecSum_ex selA.circ 8
    (fun r => ((List.finRange (prog.length + 1)).filter (fun k => decide (regBOf k = some r))).length)
    (fun x r => decide (regBOf (sSpec x).pc = some r))
    (fun r c' hext => by
      obtain ⟨b⟩ : Nonempty _ := ⟨cOrFilterFin c' wPc
        (fun k => by have := hwPc k; have := selA.ext.1; have := hext.1; omega)
        (fun x k => by rw [(selA.ext.trans hext).2 x _ (hwPc k), hsPc x k])
        (fun k => decide (regBOf k = some r))⟩
      exact ⟨{
        circ := b.circ, wire := b.wire, ext := b.ext, hbound := b.hbound, hwire := b.hwire
        heval := fun x => by rw [b.heval x]; exact exists_oneHot_eq (sSpec x).pc _ }⟩)
  have e2 : c.Extends selB.circ := selA.ext.trans selB.ext
  obtain ⟨dstOH⟩ := cBuildVecSum_ex selB.circ 8
    (fun r => ((List.finRange (prog.length + 1)).filter (fun k => decide (dstOf k = some r))).length)
    (fun x r => cpuDstOH prog (sSpec x) r)
    (fun r c' hext => by
      obtain ⟨b⟩ : Nonempty _ := ⟨cOrFilterFin c' wPc
        (fun k => by have := hwPc k; have := e2.1; have := hext.1; omega)
        (fun x k => by rw [(e2.trans hext).2 x _ (hwPc k), hsPc x k])
        (fun k => decide (dstOf k = some r))⟩
      exact ⟨{
        circ := b.circ, wire := b.wire, ext := b.ext, hbound := b.hbound, hwire := b.hwire
        heval := fun x => by
          rw [b.heval x, exists_oneHot_eq (sSpec x).pc _]
          unfold cpuDstOH; dsimp only [dstOf]; split_ifs <;> simp }⟩)
  have e3 : c.Extends dstOH.circ := e2.trans dstOH.ext
  obtain ⟨opFlag⟩ := cBuildVecSum_ex dstOH.circ 12
    (fun t => ((List.finRange (prog.length + 1)).filter (fun k => decide (tagOf k = some t))).length)
    (fun x t => cpuOpFlag prog (sSpec x) t)
    (fun t c' hext => by
      obtain ⟨b⟩ : Nonempty _ := ⟨cOrFilterFin c' wPc
        (fun k => by have := hwPc k; have := e3.1; have := hext.1; omega)
        (fun x k => by rw [(e3.trans hext).2 x _ (hwPc k), hsPc x k])
        (fun k => decide (tagOf k = some t))⟩
      exact ⟨{
        circ := b.circ, wire := b.wire, ext := b.ext, hbound := b.hbound, hwire := b.hwire
        heval := fun x => by
          rw [b.heval x, exists_oneHot_eq (sSpec x).pc _]
          unfold cpuOpFlag; dsimp only [tagOf]; split_ifs <;> simp }⟩)
  have e4 : c.Extends opFlag.circ := e3.trans opFlag.ext
  obtain ⟨immVal⟩ := cBuildVec_ex opFlag.circ w (prog.length + 1)
    (fun x j => cpuImmBit prog (sSpec x) j.1)
    (fun j c' hext => by
      let P : Fin (prog.length + 1) → Bool := fun k =>
        if h : k.1 < prog.length then instrImmBit j.1 (prog[k.1]'h) else false
      obtain ⟨b⟩ : Nonempty _ := ⟨cOrFilterFin c' wPc
        (fun k => by have := hwPc k; have := e4.1; have := hext.1; omega)
        (fun x k => by rw [(e4.trans hext).2 x _ (hwPc k), hsPc x k]) P⟩
      exact ⟨{
        circ := b.circ, wire := b.wire, ext := b.ext
        hbound := by
          have h1 := b.hbound
          have h2 : ((List.finRange (prog.length + 1)).filter P).length ≤ prog.length + 1 :=
            (List.length_filter_le _ _).trans (by simp)
          omega
        hwire := b.hwire
        heval := fun x => by rw [b.heval x]; exact exists_oneHot_eq (sSpec x).pc P }⟩)
  have e5 : c.Extends immVal.circ := e4.trans immVal.ext
  have eA5 : selA.circ.Extends immVal.circ :=
    selB.ext.trans (dstOH.ext.trans (opFlag.ext.trans immVal.ext))
  obtain ⟨valA⟩ := cSelectReg8_ex immVal.circ (regsS := fun x => (sSpec x).regs) selA.wires wRegs
    (fun r => by have := selA.hwires r; have := eA5.1; omega)
    (fun r j => by have := hwRegs r j; have := e5.1; omega)
    (fun x r => by rw [eA5.2 x _ (selA.hwires r), selA.heval x r])
    (fun x r j => by rw [e5.2 x _ (hwRegs r j), hsRegs x r j])
  have e6 : c.Extends valA.circ := e5.trans valA.ext
  have eB6 : selB.circ.Extends valA.circ :=
    dstOH.ext.trans (opFlag.ext.trans (immVal.ext.trans valA.ext))
  obtain ⟨valB⟩ := cSelectReg8_ex valA.circ (regsS := fun x => (sSpec x).regs) selB.wires wRegs
    (fun r => by have := selB.hwires r; have := eB6.1; omega)
    (fun r j => by have := hwRegs r j; have := e6.1; omega)
    (fun x r => by rw [eB6.2 x _ (selB.hwires r), selB.heval x r])
    (fun x r j => by rw [e6.2 x _ (hwRegs r j), hsRegs x r j])
  have eDstEnd : dstOH.circ.Extends valB.circ :=
    opFlag.ext.trans (immVal.ext.trans (valA.ext.trans valB.ext))
  have eOpEnd : opFlag.circ.Extends valB.circ := immVal.ext.trans (valA.ext.trans valB.ext)
  have eImmEnd : immVal.circ.Extends valB.circ := valA.ext.trans valB.ext
  exact ⟨{
    circ := valB.circ
    ext := e6.trans valB.ext
    hbound := by
      have h1 := selA.hbound; have h2 := selB.hbound; have h3 := dstOH.hbound
      have h4 := opFlag.hbound; have h5 := immVal.hbound; have h6 := valA.hbound; have h7 := valB.hbound
      have hs1 : (∑ b : Fin 8, ((List.finRange (prog.length + 1)).filter (fun a => decide (regAOf a = some b))).length) ≤ prog.length + 1 :=
        (sum_filter_eq_some_le (List.finRange (prog.length + 1)) regAOf).trans (by rw [List.length_finRange])
      have hs2 : (∑ b : Fin 8, ((List.finRange (prog.length + 1)).filter (fun a => decide (regBOf a = some b))).length) ≤ prog.length + 1 :=
        (sum_filter_eq_some_le (List.finRange (prog.length + 1)) regBOf).trans (by rw [List.length_finRange])
      have hs3 : (∑ b : Fin 8, ((List.finRange (prog.length + 1)).filter (fun a => decide (dstOf a = some b))).length) ≤ prog.length + 1 :=
        (sum_filter_eq_some_le (List.finRange (prog.length + 1)) dstOf).trans (by rw [List.length_finRange])
      have hs4 : (∑ b : Fin 12, ((List.finRange (prog.length + 1)).filter (fun a => decide (tagOf a = some b))).length) ≤ prog.length + 1 :=
        (sum_filter_eq_some_le (List.finRange (prog.length + 1)) tagOf).trans (by rw [List.length_finRange])
      have hm1 : w * (prog.length + 1) = prog.length * w + w := by ring
      have hm2 : (prog.length + 50) * w = prog.length * w + 50 * w := by ring
      omega
    wValA := valA.wires, wValB := valB.wires, wDstOH := dstOH.wires, wOpFlag := opFlag.wires, wImmVal := immVal.wires
    hwValA := fun j => by have := valA.hwires j; have := valB.ext.1; omega
    hwValB := valB.hwires
    hwDstOH := fun r => by have := dstOH.hwires r; have := eDstEnd.1; omega
    hwOpFlag := fun t => by have := opFlag.hwires t; have := eOpEnd.1; omega
    hwImmVal := fun j => by have := immVal.hwires j; have := eImmEnd.1; omega
    heValA := fun x j => by
      rw [valB.ext.2 x _ (valA.hwires j), valA.heval x j, cpuValA_eq_any]
      dsimp only [regAOf]
      congr 1; apply propext; constructor
      · rintro ⟨r, h1, h2⟩; refine ⟨r, ?_, h2⟩; split_ifs at h1 ⊢; all_goals simp_all
      · rintro ⟨r, h1, h2⟩; refine ⟨r, ?_, h2⟩; split_ifs at h1 ⊢; all_goals simp_all
    heValB := fun x j => by
      rw [valB.heval x j, cpuValB_eq_any]
      dsimp only [regBOf]
      congr 1; apply propext; constructor
      · rintro ⟨r, h1, h2⟩; refine ⟨r, ?_, h2⟩; split_ifs at h1 ⊢; all_goals simp_all
      · rintro ⟨r, h1, h2⟩; refine ⟨r, ?_, h2⟩; split_ifs at h1 ⊢; all_goals simp_all
    heDstOH := fun x r => by rw [eDstEnd.2 x _ (dstOH.hwires r), dstOH.heval x r]
    heOpFlag := fun x t => by rw [eOpEnd.2 x _ (opFlag.hwires t), opFlag.heval x t]
    heImmVal := fun x j => by rw [eImmEnd.2 x _ (immVal.hwires j), immVal.heval x j] }⟩

/-- Modular ALU bundle: computes `a + b`, `a - b`, `a < b`, `a ^^^ b`, `a <<< b`, `a >>> b`. -/
structure CRamALU {nIn w : ℕ} (c₀ : WireCirc nIn)
    (sa sb : (Fin nIn → Bool) → BitVec w) where
  circ : WireCirc nIn
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + (10 * w * w + 20 * w + 5)
  wAdd : Fin w → ℕ
  wSub : Fin w → ℕ
  wLt : ℕ
  wXor : Fin w → ℕ
  wShl : Fin w → ℕ
  wShr : Fin w → ℕ
  hwAdd : ∀ j, wAdd j < nIn + 1 + circ.numGates
  hwSub : ∀ j, wSub j < nIn + 1 + circ.numGates
  hwLt : wLt < nIn + 1 + circ.numGates
  hwXor : ∀ j, wXor j < nIn + 1 + circ.numGates
  hwShl : ∀ j, wShl j < nIn + 1 + circ.numGates
  hwShr : ∀ j, wShr j < nIn + 1 + circ.numGates
  heAdd : ∀ x j, circ.evalNat x (wAdd j) = (sa x + sb x).getLsbD j.1
  heSub : ∀ x j, circ.evalNat x (wSub j) = (sa x - sb x).getLsbD j.1
  heLt : ∀ x, circ.evalNat x wLt = decide ((sa x).toNat < (sb x).toNat)
  heXor : ∀ x j, circ.evalNat x (wXor j) = (sa x ^^^ sb x).getLsbD j.1
  heShl : ∀ x j, circ.evalNat x (wShl j) = (sa x <<< (sb x).toNat).getLsbD j.1
  heShr : ∀ x j, circ.evalNat x (wShr j) = (sa x >>> (sb x).toNat).getLsbD j.1

lemma cRamALU_ex {nIn w : ℕ} (c : WireCirc nIn) {sa sb : (Fin nIn → Bool) → BitVec w}
    (wa wb : Fin w → ℕ)
    (hwa : ∀ j, wa j < nIn + 1 + c.numGates) (hwb : ∀ j, wb j < nIn + 1 + c.numGates)
    (hsa : ∀ x j, c.evalNat x (wa j) = (sa x).getLsbD j.1)
    (hsb : ∀ x j, c.evalNat x (wb j) = (sb x).getLsbD j.1) :
    Nonempty (CRamALU c sa sb) := by
  obtain ⟨addR⟩ : Nonempty _ :=
    ⟨cRippleAdd c wa wb nIn hwa hwb (by omega) hsa hsb (fun x => c.evalNat_false x)⟩
  obtain ⟨notB⟩ : Nonempty _ :=
    ⟨cNotVec addR.circ wb
      (fun j => by have := hwb j; have := addR.ext.1; omega)
      (fun x j => (addR.ext.2 x _ (hwb j)).trans (hsb x j))⟩
  obtain ⟨cTrue⟩ : Nonempty _ := ⟨cConst notB.circ true⟩
  have ext3 : c.Extends cTrue.circ := addR.ext.trans (notB.ext.trans cTrue.ext)
  obtain ⟨subR⟩ : Nonempty _ :=
    ⟨cRippleAdd cTrue.circ wa notB.wires cTrue.wire
      (fun j => by have := hwa j; have := ext3.1; omega)
      (fun j => by have := notB.hwires j; have := cTrue.ext.1; omega) cTrue.hwire
      (fun x j => (ext3.2 x _ (hwa j)).trans (hsa x j))
      (fun x j => (cTrue.ext.2 x _ (notB.hwires j)).trans (notB.heval x j))
      cTrue.heval⟩
  obtain ⟨ltB⟩ : Nonempty _ :=
    ⟨cGate subR.circ subR.coutW nIn subR.hcoutW (by omega)
      subR.hcoutEval (fun x => subR.circ.evalNat_false x) (fun b _ => !b)⟩
  have ext5 : c.Extends ltB.circ := ext3.trans (subR.ext.trans ltB.ext)
  obtain ⟨xorR⟩ : Nonempty _ :=
    ⟨cXorVec ltB.circ wa wb
      (fun j => by have := hwa j; have := ext5.1; omega)
      (fun j => by have := hwb j; have := ext5.1; omega)
      (fun x j => (ext5.2 x _ (hwa j)).trans (hsa x j))
      (fun x j => (ext5.2 x _ (hwb j)).trans (hsb x j))⟩
  have ext6 : c.Extends xorR.circ := ext5.trans xorR.ext
  obtain ⟨shlR⟩ : Nonempty _ :=
    ⟨cShlVec xorR.circ wa wb
      (fun j => by have := hwa j; have := ext6.1; omega)
      (fun j => by have := hwb j; have := ext6.1; omega)
      (fun x j => (ext6.2 x _ (hwa j)).trans (hsa x j))
      (fun x j => (ext6.2 x _ (hwb j)).trans (hsb x j))⟩
  have ext7 : c.Extends shlR.circ := ext6.trans shlR.ext
  obtain ⟨shrR⟩ : Nonempty _ :=
    ⟨cShrVec shlR.circ wa wb
      (fun j => by have := hwa j; have := ext7.1; omega)
      (fun j => by have := hwb j; have := ext7.1; omega)
      (fun x j => (ext7.2 x _ (hwa j)).trans (hsa x j))
      (fun x j => (ext7.2 x _ (hwb j)).trans (hsb x j))⟩
  have eFromXor : xorR.circ.Extends shrR.circ := shlR.ext.trans shrR.ext
  have eFromLt : ltB.circ.Extends shrR.circ := xorR.ext.trans eFromXor
  have eFromSub : subR.circ.Extends shrR.circ := ltB.ext.trans eFromLt
  have eFromAdd : addR.circ.Extends shrR.circ :=
    notB.ext.trans (cTrue.ext.trans (subR.ext.trans eFromSub))
  have hbv : ∀ v : BitVec w, BitVec.ofNat w v.toNat = v := fun v =>
    BitVec.eq_of_toNat_eq (by simp)
  exact ⟨{
    circ := shrR.circ
    ext := ext7.trans shrR.ext
    hbound := by
      have := addR.hbound; have := notB.hbound; have := cTrue.hbound; have := subR.hbound
      have := ltB.hbound; have := xorR.hbound; have := shlR.hbound; have := shrR.hbound
      have hsh : w * (4 * w + 2) = 4 * (w * w) + 2 * w := by ring
      have h10 : 10 * w * w = 10 * (w * w) := by ring
      omega
    wAdd := addR.sumW, wSub := subR.sumW, wLt := ltB.wire, wXor := xorR.wires,
    wShl := shlR.wires, wShr := shrR.wires
    hwAdd := fun j => by have := addR.hsumW j; have := eFromAdd.1; omega
    hwSub := fun j => by have := subR.hsumW j; have := eFromSub.1; omega
    hwLt := by have := ltB.hwire; have := eFromLt.1; omega
    hwXor := fun j => by have := xorR.hwires j; have := eFromXor.1; omega
    hwShl := fun j => by have := shlR.hwires j; have := shrR.ext.1; omega
    hwShr := shrR.hwires
    heAdd := fun x j => by
      rw [eFromAdd.2 x _ (addR.hsumW j), addR.hsumEval x j]
      exact congrFun (rippleAdd_add_bitVec (sa x) (sb x)) j
    heSub := fun x j => by
      rw [eFromSub.2 x _ (subR.hsumW j), subR.hsumEval x j]
      exact congrFun (rippleAdd_sub_bitVec (sa x) (sb x)) j
    heLt := fun x => by
      rw [eFromLt.2 x _ ltB.hwire, ltB.heval x, rippleAdd_lt_iff,
        bitsToNat_bitVec_getLsbD, bitsToNat_bitVec_getLsbD]
    heXor := fun x j => by
      rw [eFromXor.2 x _ (xorR.hwires j), xorR.heval x j]; simp
    heShl := fun x j => by
      rw [shrR.ext.2 x _ (shlR.hwires j), shlR.heval x j,
        bitsToNat_bitVec_getLsbD, bitsToNat_bitVec_getLsbD, hbv]
    heShr := fun x j => by
      rw [shrR.heval x j,
        bitsToNat_bitVec_getLsbD, bitsToNat_bitVec_getLsbD, hbv] }⟩

/-- Compute `cpuWriteValBit` in `15 * w` gates. -/
lemma cRamWriteVal_ex {nIn w : ℕ} (prog : RAMProgram) (c : WireCirc nIn)
    {sSpec : (Fin nIn → Bool) → CPUState prog w}
    {coinSpec : (Fin nIn → Bool) → Bool} {readSpec : (Fin nIn → Bool) → BitVec w}
    (wOpFlag : Fin 12 → ℕ) (wImmVal wReadVal wAdd wSub wXor wShl wShr : Fin w → ℕ) (wCoin : ℕ)
    (hwOp : ∀ t, wOpFlag t < nIn + 1 + c.numGates)
    (hwImm : ∀ j, wImmVal j < nIn + 1 + c.numGates)
    (hwRd : ∀ j, wReadVal j < nIn + 1 + c.numGates)
    (hwAdd : ∀ j, wAdd j < nIn + 1 + c.numGates)
    (hwSub : ∀ j, wSub j < nIn + 1 + c.numGates)
    (hwXor : ∀ j, wXor j < nIn + 1 + c.numGates)
    (hwShl : ∀ j, wShl j < nIn + 1 + c.numGates)
    (hwShr : ∀ j, wShr j < nIn + 1 + c.numGates)
    (hwCoin : wCoin < nIn + 1 + c.numGates)
    (heOp : ∀ x t, c.evalNat x (wOpFlag t) = cpuOpFlag prog (sSpec x) t)
    (heImm : ∀ x j, c.evalNat x (wImmVal j) = cpuImmBit prog (sSpec x) j.1)
    (heRd : ∀ x j, c.evalNat x (wReadVal j) = (readSpec x).getLsbD j.1)
    (heAdd : ∀ x j, c.evalNat x (wAdd j) = (cpuValA prog (sSpec x) + cpuValB prog (sSpec x)).getLsbD j.1)
    (heSub : ∀ x j, c.evalNat x (wSub j) = (cpuValA prog (sSpec x) - cpuValB prog (sSpec x)).getLsbD j.1)
    (heXor : ∀ x j, c.evalNat x (wXor j) = (cpuValA prog (sSpec x) ^^^ cpuValB prog (sSpec x)).getLsbD j.1)
    (heShl : ∀ x j, c.evalNat x (wShl j) = (cpuValA prog (sSpec x) <<< (cpuValB prog (sSpec x)).toNat).getLsbD j.1)
    (heShr : ∀ x j, c.evalNat x (wShr j) = (cpuValA prog (sSpec x) >>> (cpuValB prog (sSpec x)).toNat).getLsbD j.1)
    (heCoin : ∀ x, c.evalNat x wCoin = coinSpec x) :
    Nonempty (CVec c w (fun x j => cpuWriteValBit prog (sSpec x) (coinSpec x) (readSpec x) j) (15 * w)) := by
  obtain ⟨out⟩ := cBuildVec_ex c w 15
    (fun x j => cpuWriteValBit prog (sSpec x) (coinSpec x) (readSpec x) j)
    (fun j c' hext => by
      obtain ⟨g0⟩ : Nonempty _ := ⟨cGate c' (wOpFlag 0) (wImmVal j)
        (by have := hwOp 0; have := hext.1; omega) (by have := hwImm j; have := hext.1; omega)
        (fun x => (hext.2 x _ (hwOp 0)).trans (heOp x 0))
        (fun x => (hext.2 x _ (hwImm j)).trans (heImm x j)) (· && ·)⟩
      have e0 : c.Extends g0.circ := hext.trans g0.ext
      obtain ⟨g1⟩ : Nonempty _ := ⟨cGate g0.circ (wOpFlag 1) (wReadVal j)
        (by have := hwOp 1; have := e0.1; omega) (by have := hwRd j; have := e0.1; omega)
        (fun x => (e0.2 x _ (hwOp 1)).trans (heOp x 1))
        (fun x => (e0.2 x _ (hwRd j)).trans (heRd x j)) (· && ·)⟩
      obtain ⟨o1⟩ : Nonempty _ := ⟨cGate g1.circ g0.wire g1.wire
        (by have := g0.hwire; have := g1.ext.1; omega) g1.hwire
        (fun x => (g1.ext.2 x _ g0.hwire).trans (g0.heval x)) g1.heval (· || ·)⟩
      have e1 : c.Extends o1.circ := e0.trans (g1.ext.trans o1.ext)
      obtain ⟨g3⟩ : Nonempty _ := ⟨cGate o1.circ (wOpFlag 3) (wAdd j)
        (by have := hwOp 3; have := e1.1; omega) (by have := hwAdd j; have := e1.1; omega)
        (fun x => (e1.2 x _ (hwOp 3)).trans (heOp x 3))
        (fun x => (e1.2 x _ (hwAdd j)).trans (heAdd x j)) (· && ·)⟩
      obtain ⟨o2⟩ : Nonempty _ := ⟨cGate g3.circ o1.wire g3.wire
        (by have := o1.hwire; have := g3.ext.1; omega) g3.hwire
        (fun x => (g3.ext.2 x _ o1.hwire).trans (o1.heval x)) g3.heval (· || ·)⟩
      have e2 : c.Extends o2.circ := e1.trans (g3.ext.trans o2.ext)
      obtain ⟨g4⟩ : Nonempty _ := ⟨cGate o2.circ (wOpFlag 4) (wSub j)
        (by have := hwOp 4; have := e2.1; omega) (by have := hwSub j; have := e2.1; omega)
        (fun x => (e2.2 x _ (hwOp 4)).trans (heOp x 4))
        (fun x => (e2.2 x _ (hwSub j)).trans (heSub x j)) (· && ·)⟩
      obtain ⟨o3⟩ : Nonempty _ := ⟨cGate g4.circ o2.wire g4.wire
        (by have := o2.hwire; have := g4.ext.1; omega) g4.hwire
        (fun x => (g4.ext.2 x _ o2.hwire).trans (o2.heval x)) g4.heval (· || ·)⟩
      have e3 : c.Extends o3.circ := e2.trans (g4.ext.trans o3.ext)
      obtain ⟨g5⟩ : Nonempty _ := ⟨cGate o3.circ (wOpFlag 5) (wXor j)
        (by have := hwOp 5; have := e3.1; omega) (by have := hwXor j; have := e3.1; omega)
        (fun x => (e3.2 x _ (hwOp 5)).trans (heOp x 5))
        (fun x => (e3.2 x _ (hwXor j)).trans (heXor x j)) (· && ·)⟩
      obtain ⟨o4⟩ : Nonempty _ := ⟨cGate g5.circ o3.wire g5.wire
        (by have := o3.hwire; have := g5.ext.1; omega) g5.hwire
        (fun x => (g5.ext.2 x _ o3.hwire).trans (o3.heval x)) g5.heval (· || ·)⟩
      have e4 : c.Extends o4.circ := e3.trans (g5.ext.trans o4.ext)
      obtain ⟨g6⟩ : Nonempty _ := ⟨cGate o4.circ (wOpFlag 6) (wShl j)
        (by have := hwOp 6; have := e4.1; omega) (by have := hwShl j; have := e4.1; omega)
        (fun x => (e4.2 x _ (hwOp 6)).trans (heOp x 6))
        (fun x => (e4.2 x _ (hwShl j)).trans (heShl x j)) (· && ·)⟩
      obtain ⟨o5⟩ : Nonempty _ := ⟨cGate g6.circ o4.wire g6.wire
        (by have := o4.hwire; have := g6.ext.1; omega) g6.hwire
        (fun x => (g6.ext.2 x _ o4.hwire).trans (o4.heval x)) g6.heval (· || ·)⟩
      have e5 : c.Extends o5.circ := e4.trans (g6.ext.trans o5.ext)
      obtain ⟨g7⟩ : Nonempty _ := ⟨cGate o5.circ (wOpFlag 7) (wShr j)
        (by have := hwOp 7; have := e5.1; omega) (by have := hwShr j; have := e5.1; omega)
        (fun x => (e5.2 x _ (hwOp 7)).trans (heOp x 7))
        (fun x => (e5.2 x _ (hwShr j)).trans (heShr x j)) (· && ·)⟩
      obtain ⟨o6⟩ : Nonempty _ := ⟨cGate g7.circ o5.wire g7.wire
        (by have := o5.hwire; have := g7.ext.1; omega) g7.hwire
        (fun x => (g7.ext.2 x _ o5.hwire).trans (o5.heval x)) g7.heval (· || ·)⟩
      have e6 : c.Extends o6.circ := e5.trans (g7.ext.trans o6.ext)
      have hg9_eval : ∀ x, o6.circ.evalNat x (if j.1 = 0 then wCoin else nIn) =
          (if j.1 = 0 then coinSpec x else false) := fun x => by
        by_cases hj : j.1 = 0
        · rw [if_pos hj, if_pos hj, e6.2 x _ hwCoin, heCoin x]
        · rw [if_neg hj, if_neg hj, o6.circ.evalNat_false]
      obtain ⟨g9⟩ : Nonempty _ :=
        ⟨cGate o6.circ (wOpFlag 9) (if j.1 = 0 then wCoin else nIn)
          (by have := hwOp 9; have := e6.1; omega)
          (by by_cases hj : j.1 = 0
              · rw [if_pos hj]; have := hwCoin; have := e6.1; omega
              · rw [if_neg hj]; omega)
          (fun x => (e6.2 x _ (hwOp 9)).trans (heOp x 9))
          hg9_eval (· && ·)⟩
      obtain ⟨o7⟩ : Nonempty _ := ⟨cGate g9.circ o6.wire g9.wire
        (by have := o6.hwire; have := g9.ext.1; omega) g9.hwire
        (fun x => (g9.ext.2 x _ o6.hwire).trans (o6.heval x)) g9.heval (· || ·)⟩
      have extAll : c'.Extends o7.circ :=
        g0.ext.trans (g1.ext.trans (o1.ext.trans (g3.ext.trans (o2.ext.trans (g4.ext.trans
          (o3.ext.trans (g5.ext.trans (o4.ext.trans (g6.ext.trans (o5.ext.trans (g7.ext.trans
            (o6.ext.trans (g9.ext.trans o7.ext)))))))))))))
      exact ⟨{
        circ := o7.circ, wire := o7.wire, ext := extAll
        hbound := by
          have := g0.hbound; have := g1.hbound; have := o1.hbound; have := g3.hbound
          have := o2.hbound; have := g4.hbound; have := o3.hbound; have := g5.hbound
          have := o4.hbound; have := g6.hbound; have := o5.hbound; have := g7.hbound
          have := o6.hbound; have := g9.hbound; have := o7.hbound; omega
        hwire := o7.hwire, heval := o7.heval }⟩)
  exact ⟨{
    circ := out.circ, wires := out.wires, ext := out.ext
    hbound := by have := out.hbound; omega
    hwires := out.hwires, heval := out.heval }⟩

/-- Compute `nextPcOH` in `≤ 10 * (prog.length + 1) + 2` gates. -/
lemma cRamNextPc_ex {nIn w : ℕ} (prog : RAMProgram) (c : WireCirc nIn)
    {sSpec : (Fin nIn → Bool) → CPUState prog w}
    {coinSpec : (Fin nIn → Bool) → Bool} {readSpec : (Fin nIn → Bool) → BitVec w}
    (wPc : Fin (prog.length + 1) → ℕ) (wHalted wLt : ℕ)
    (hwPc : ∀ k, wPc k < nIn + 1 + c.numGates)
    (hwHalted : wHalted < nIn + 1 + c.numGates) (hwLt : wLt < nIn + 1 + c.numGates)
    (hsPc : ∀ x k, c.evalNat x (wPc k) = decide (k = (sSpec x).pc))
    (hsHalted : ∀ x, c.evalNat x wHalted = (sSpec x).halted)
    (hsLt : ∀ x, c.evalNat x wLt = decide ((cpuValA prog (sSpec x)).toNat < (cpuValB prog (sSpec x)).toNat)) :
    Nonempty (CVec c (prog.length + 1)
      (fun x k' => decide (k' = (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.pc))
      (10 * (prog.length + 1) + 2)) := by
  obtain ⟨activeNotLt⟩ : Nonempty _ :=
    ⟨cGate c wHalted wLt hwHalted hwLt hsHalted hsLt (fun h l => !h && !l)⟩
  obtain ⟨activeLt⟩ : Nonempty _ :=
    ⟨cGate activeNotLt.circ wHalted wLt
      (by have := activeNotLt.ext.1; omega) (by have := activeNotLt.ext.1; omega)
      (fun x => (activeNotLt.ext.2 x _ hwHalted).trans (hsHalted x))
      (fun x => (activeNotLt.ext.2 x _ hwLt).trans (hsLt x)) (fun h l => !h && l)⟩
  have ext2 : c.Extends activeLt.circ := activeNotLt.ext.trans activeLt.ext
  let pcCost (k' : Fin (prog.length + 1)) : ℕ :=
    ((List.finRange (prog.length + 1)).filter (fun k => decide (uncondTarget prog k = some k'))).length +
    ((List.finRange (prog.length + 1)).filter (fun k => decide (brNotTakenTarget prog k = some k'))).length +
    ((List.finRange (prog.length + 1)).filter (fun k => decide (brTakenTarget prog k = some k'))).length + 7
  obtain ⟨nextPc⟩ := cBuildVecSum_ex activeLt.circ (prog.length + 1) pcCost
    (fun x k' => decide (k' = (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.pc))
    (fun k' c' hext => by
      have e0 : c.Extends c' := ext2.trans hext
      obtain ⟨stay⟩ : Nonempty _ := ⟨cGate c' wHalted (wPc k')
        (by have := e0.1; omega) (by have := hwPc k'; have := e0.1; omega)
        (fun x => (e0.2 x _ hwHalted).trans (hsHalted x))
        (fun x => (e0.2 x _ (hwPc k')).trans (hsPc x k')) (· && ·)⟩
      have eS0 : c.Extends stay.circ := e0.trans stay.ext
      obtain ⟨unc⟩ : Nonempty _ := ⟨cOrFilterFin stay.circ wPc
        (fun k => by have := hwPc k; have := eS0.1; omega)
        (fun x k => (eS0.2 x _ (hwPc k)).trans (hsPc x k))
        (fun k => decide (uncondTarget prog k = some k'))⟩
      have eUnc0 : c.Extends unc.circ := eS0.trans unc.ext
      obtain ⟨uncA⟩ : Nonempty _ := ⟨cGate unc.circ wHalted unc.wire
        (by have := eUnc0.1; omega) unc.hwire
        (fun x => (eUnc0.2 x _ hwHalted).trans (hsHalted x))
        unc.heval (fun h u => !h && u)⟩
      have eU : c.Extends uncA.circ := eUnc0.trans uncA.ext
      obtain ⟨bnt⟩ : Nonempty _ := ⟨cOrFilterFin uncA.circ wPc
        (fun k => by have := hwPc k; have := eU.1; omega)
        (fun x k => (eU.2 x _ (hwPc k)).trans (hsPc x k))
        (fun k => decide (brNotTakenTarget prog k = some k'))⟩
      have eB1 : activeNotLt.circ.Extends bnt.circ :=
        activeLt.ext.trans (hext.trans (stay.ext.trans (unc.ext.trans (uncA.ext.trans bnt.ext))))
      obtain ⟨bntA⟩ : Nonempty _ := ⟨cGate bnt.circ activeNotLt.wire bnt.wire
        (by have := activeNotLt.hwire; have := eB1.1; omega) bnt.hwire
        (fun x => (eB1.2 x _ activeNotLt.hwire).trans (activeNotLt.heval x)) bnt.heval (· && ·)⟩
      have eB2 : c.Extends bntA.circ := eU.trans (bnt.ext.trans bntA.ext)
      obtain ⟨bt⟩ : Nonempty _ := ⟨cOrFilterFin bntA.circ wPc
        (fun k => by have := hwPc k; have := eB2.1; omega)
        (fun x k => (eB2.2 x _ (hwPc k)).trans (hsPc x k))
        (fun k => decide (brTakenTarget prog k = some k'))⟩
      have eT1 : activeLt.circ.Extends bt.circ :=
        hext.trans (stay.ext.trans (unc.ext.trans (uncA.ext.trans (bnt.ext.trans (bntA.ext.trans bt.ext)))))
      obtain ⟨btA⟩ : Nonempty _ := ⟨cGate bt.circ activeLt.wire bt.wire
        (by have := activeLt.hwire; have := eT1.1; omega) bt.hwire
        (fun x => (eT1.2 x _ activeLt.hwire).trans (activeLt.heval x)) bt.heval (· && ·)⟩
      have eUA : uncA.circ.Extends btA.circ := bnt.ext.trans (bntA.ext.trans (bt.ext.trans btA.ext))
      have eS : stay.circ.Extends btA.circ := unc.ext.trans (uncA.ext.trans eUA)
      obtain ⟨o1⟩ : Nonempty _ := ⟨cGate btA.circ stay.wire uncA.wire
        (by have := stay.hwire; have := eS.1; omega)
        (by have := uncA.hwire; have := eUA.1; omega)
        (fun x => (eS.2 x _ stay.hwire).trans (stay.heval x))
        (fun x => (eUA.2 x _ uncA.hwire).trans (uncA.heval x)) (· || ·)⟩
      have eBntO1 : bntA.circ.Extends o1.circ := bt.ext.trans (btA.ext.trans o1.ext)
      obtain ⟨o2⟩ : Nonempty _ := ⟨cGate o1.circ bntA.wire btA.wire
        (by have := bntA.hwire; have := eBntO1.1; omega)
        (by have := btA.hwire; have := o1.ext.1; omega)
        (fun x => (eBntO1.2 x _ bntA.hwire).trans (bntA.heval x))
        (fun x => (o1.ext.2 x _ btA.hwire).trans (btA.heval x)) (· || ·)⟩
      obtain ⟨o3⟩ : Nonempty _ := ⟨cGate o2.circ o1.wire o2.wire
        (by have := o1.hwire; have := o2.ext.1; omega) o2.hwire
        (fun x => (o2.ext.2 x _ o1.hwire).trans (o1.heval x)) o2.heval (· || ·)⟩
      exact ⟨{
        circ := o3.circ, wire := o3.wire
        ext := stay.ext.trans (eS.trans (o1.ext.trans (o2.ext.trans o3.ext)))
        hbound := by
          have := stay.hbound; have := unc.hbound; have := uncA.hbound; have := bnt.hbound
          have := bntA.hbound; have := bt.hbound; have := btA.hbound
          have := o1.hbound; have := o2.hbound; have := o3.hbound
          dsimp only [pcCost]; omega
        hwire := o3.hwire
        heval := fun x => by
          rw [o3.heval x, exists_oneHot_eq (sSpec x).pc _, exists_oneHot_eq (sSpec x).pc _,
            exists_oneHot_eq (sSpec x).pc _]
          exact (cpuStep_nextPc_eq prog (sSpec x) (coinSpec x) (readSpec x) k').symm }⟩)
  exact ⟨{
    circ := nextPc.circ, wires := nextPc.wires, ext := ext2.trans nextPc.ext
    hbound := by
      have h1 := activeNotLt.hbound; have h2 := activeLt.hbound; have h3 := nextPc.hbound
      have hpcSum : ∑ k' : Fin (prog.length + 1), pcCost k' ≤ 10 * (prog.length + 1) := by
        dsimp only [pcCost]
        simp_rw [Finset.sum_add_distrib]
        have hs1 : (∑ k' : Fin (prog.length + 1), ((List.finRange (prog.length + 1)).filter (fun k => decide (uncondTarget prog k = some k'))).length) ≤ prog.length + 1 :=
          (sum_filter_eq_some_le (List.finRange (prog.length + 1)) (uncondTarget prog)).trans (by rw [List.length_finRange])
        have hs2 : (∑ k' : Fin (prog.length + 1), ((List.finRange (prog.length + 1)).filter (fun k => decide (brNotTakenTarget prog k = some k'))).length) ≤ prog.length + 1 :=
          (sum_filter_eq_some_le (List.finRange (prog.length + 1)) (brNotTakenTarget prog)).trans (by rw [List.length_finRange])
        have hs3 : (∑ k' : Fin (prog.length + 1), ((List.finRange (prog.length + 1)).filter (fun k => decide (brTakenTarget prog k = some k'))).length) ≤ prog.length + 1 :=
          (sum_filter_eq_some_le (List.finRange (prog.length + 1)) (brTakenTarget prog)).trans (by rw [List.length_finRange])
        have hs4 : (∑ _k' : Fin (prog.length + 1), 7) = 7 * (prog.length + 1) := by simp [mul_comm]
        omega
      omega
    hwires := nextPc.hwires, heval := nextPc.heval }⟩

/-- Bundled outputs of `cRamFinish` (computing the full `cpuStep` result given `readVal`). -/
structure CRamStepOut {nIn : ℕ} (prog : RAMProgram) (w : ℕ) (c₀ : WireCirc nIn)
    (sSpec : (Fin nIn → Bool) → CPUState prog w)
    (coinSpec : (Fin nIn → Bool) → Bool)
    (readSpec : (Fin nIn → Bool) → BitVec w) where
  circ : WireCirc nIn
  ext : c₀.Extends circ
  hbound : circ.numGates ≤ c₀.numGates + (15 * prog.length + 12 * w * w + 80 * w + 60)
  wNextPc : Fin (prog.length + 1) → ℕ
  wNextRegs : Fin 8 → Fin w → ℕ
  wNextHalted : ℕ
  wNextAccepted : ℕ
  wCoinUsed : ℕ
  wMemAct : ℕ
  wMemWr : ℕ
  wIsLoadMem : ℕ
  wMemAddr : Fin w → ℕ
  wMemVal : Fin w → ℕ
  hwNextPc : ∀ k, wNextPc k < nIn + 1 + circ.numGates
  hwNextRegs : ∀ r j, wNextRegs r j < nIn + 1 + circ.numGates
  hwNextHalted : wNextHalted < nIn + 1 + circ.numGates
  hwNextAccepted : wNextAccepted < nIn + 1 + circ.numGates
  hwCoinUsed : wCoinUsed < nIn + 1 + circ.numGates
  hwMemAct : wMemAct < nIn + 1 + circ.numGates
  hwMemWr : wMemWr < nIn + 1 + circ.numGates
  hwIsLoadMem : wIsLoadMem < nIn + 1 + circ.numGates
  hwMemAddr : ∀ j, wMemAddr j < nIn + 1 + circ.numGates
  hwMemVal : ∀ j, wMemVal j < nIn + 1 + circ.numGates
  heNextPc : ∀ x k, circ.evalNat x (wNextPc k) =
    decide (k = (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.pc)
  heNextRegs : ∀ x r j, circ.evalNat x (wNextRegs r j) =
    ((cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.regs r).getLsbD j.1
  heNextHalted : ∀ x, circ.evalNat x wNextHalted =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.halted
  heNextAccepted : ∀ x, circ.evalNat x wNextAccepted =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.accepted
  heCoinUsed : ∀ x, circ.evalNat x wCoinUsed =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).coinUsed
  heMemAct : ∀ x, circ.evalNat x wMemAct =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memAct
  heMemWr : ∀ x, circ.evalNat x wMemWr =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memWr
  heIsLoadMem : ∀ x, circ.evalNat x wIsLoadMem =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).isLoadMem
  heMemAddr : ∀ x j, circ.evalNat x (wMemAddr j) =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memAddr.getLsbD j.1
  heMemVal : ∀ x j, circ.evalNat x (wMemVal j) =
    (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memVal.getLsbD j.1

/-- Complete a single RAM step from decoded operands + `coin` + `readVal`. -/
lemma cRamFinish_ex {nIn : ℕ} (prog : RAMProgram) (w : ℕ) (c : WireCirc nIn)
    {sSpec : (Fin nIn → Bool) → CPUState prog w}
    {coinSpec : (Fin nIn → Bool) → Bool} {readSpec : (Fin nIn → Bool) → BitVec w}
    (dec : CRamDecode prog w c sSpec)
    (cCur : WireCirc nIn) (hExtDec : dec.circ.Extends cCur)
    (wPc : Fin (prog.length + 1) → ℕ) (wRegs : Fin 8 → Fin w → ℕ)
    (wHalted wAccepted wCoin : ℕ) (wReadVal : Fin w → ℕ)
    (hwPc : ∀ k, wPc k < nIn + 1 + cCur.numGates)
    (hwRegs : ∀ r j, wRegs r j < nIn + 1 + cCur.numGates)
    (hwHalted : wHalted < nIn + 1 + cCur.numGates)
    (hwAccepted : wAccepted < nIn + 1 + cCur.numGates)
    (hwCoin : wCoin < nIn + 1 + cCur.numGates)
    (hwReadVal : ∀ j, wReadVal j < nIn + 1 + cCur.numGates)
    (hsPc : ∀ x k, cCur.evalNat x (wPc k) = decide (k = (sSpec x).pc))
    (hsRegs : ∀ x r j, cCur.evalNat x (wRegs r j) = ((sSpec x).regs r).getLsbD j.1)
    (hsHalted : ∀ x, cCur.evalNat x wHalted = (sSpec x).halted)
    (hsAccepted : ∀ x, cCur.evalNat x wAccepted = (sSpec x).accepted)
    (hsCoin : ∀ x, cCur.evalNat x wCoin = coinSpec x)
    (hsReadVal : ∀ x j, cCur.evalNat x (wReadVal j) = (readSpec x).getLsbD j.1) :
    Nonempty (CRamStepOut prog w cCur sSpec coinSpec readSpec) := by
  obtain ⟨alu⟩ := cRamALU_ex cCur dec.wValA dec.wValB
    (fun j => by have := dec.hwValA j; have := hExtDec.1; omega)
    (fun j => by have := dec.hwValB j; have := hExtDec.1; omega)
    (fun x j => by rw [hExtDec.2 x _ (dec.hwValA j), dec.heValA x j])
    (fun x j => by rw [hExtDec.2 x _ (dec.hwValB j), dec.heValB x j])
  have eDecALU : dec.circ.Extends alu.circ := hExtDec.trans alu.ext
  obtain ⟨wv⟩ := cRamWriteVal_ex prog alu.circ (sSpec := sSpec) (coinSpec := coinSpec) (readSpec := readSpec)
    dec.wOpFlag dec.wImmVal wReadVal alu.wAdd alu.wSub alu.wXor alu.wShl alu.wShr wCoin
    (fun t => by have := dec.hwOpFlag t; have := eDecALU.1; omega)
    (fun j => by have := dec.hwImmVal j; have := eDecALU.1; omega)
    (fun j => by have := hwReadVal j; have := alu.ext.1; omega)
    alu.hwAdd alu.hwSub alu.hwXor alu.hwShl alu.hwShr
    (by have := alu.ext.1; omega)
    (fun x t => by rw [eDecALU.2 x _ (dec.hwOpFlag t), dec.heOpFlag x t])
    (fun x j => by rw [eDecALU.2 x _ (dec.hwImmVal j), dec.heImmVal x j])
    (fun x j => by rw [alu.ext.2 x _ (hwReadVal j), hsReadVal x j])
    alu.heAdd alu.heSub alu.heXor alu.heShl alu.heShr
    (fun x => by rw [alu.ext.2 x _ hwCoin, hsCoin x])
  have eWV : cCur.Extends wv.circ := alu.ext.trans wv.ext
  have eDecWV : dec.circ.Extends wv.circ := hExtDec.trans eWV
  obtain ⟨wrEn⟩ := cBuildVec_ex wv.circ 8 1 (fun x r => !(sSpec x).halted && cpuDstOH prog (sSpec x) r)
    (fun r c' hext =>
      ⟨cGate c' wHalted (dec.wDstOH r)
        (by have := eWV.1; have := hext.1; omega)
        (by have := dec.hwDstOH r; have := eDecWV.1; have := hext.1; omega)
        (fun x => by rw [(eWV.trans hext).2 x _ hwHalted, hsHalted x])
        (fun x => by rw [(eDecWV.trans hext).2 x _ (dec.hwDstOH r), dec.heDstOH x r])
        (fun h d => !h && d)⟩)
  obtain ⟨nextRegs⟩ := cBuildVec_ex wrEn.circ (8 * w) 3
    (fun x rj =>
      have hwpos : 0 < w := by
        cases w with
        | zero => exact absurd rj.2 (by simp)
        | succ _ => exact Nat.succ_pos _
      let r : Fin 8 := ⟨rj.1 / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq rj.2 (mul_comm 8 w))⟩
      let j : Fin w := ⟨rj.1 % w, Nat.mod_lt _ hwpos⟩
      ((cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).next.regs r).getLsbD j.1)
    (fun rj c' hext => by
      have hwpos : 0 < w := by
        cases w with
        | zero => exact absurd rj.2 (by simp)
        | succ _ => exact Nat.succ_pos _
      let r : Fin 8 := ⟨rj.1 / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq rj.2 (mul_comm 8 w))⟩
      let j : Fin w := ⟨rj.1 % w, Nat.mod_lt _ hwpos⟩
      obtain ⟨m⟩ : Nonempty _ := ⟨cMux c' (wrEn.wires r) (wRegs r j) (wv.wires j)
        (by have := wrEn.hwires r; have := hext.1; omega)
        (by have := hwRegs r j; have := eWV.1; have := wrEn.ext.1; have := hext.1; omega)
        (by have := wv.hwires j; have := wrEn.ext.1; have := hext.1; omega)
        (fun x => (hext.2 x _ (wrEn.hwires r)).trans (wrEn.heval x r))
        (fun x => ((eWV.trans (wrEn.ext.trans hext)).2 x _ (hwRegs r j)).trans (hsRegs x r j))
        (fun x => ((wrEn.ext.trans hext).2 x _ (wv.hwires j)).trans (wv.heval x j))⟩
      exact ⟨{
        circ := m.circ, wire := m.wire, ext := m.ext, hbound := m.hbound, hwire := m.hwire
        heval := fun x => by rw [m.heval x]; exact (cpuStep_nextRegs_eq prog (sSpec x) (coinSpec x) (readSpec x) r j).symm }⟩)
  have eNR : cCur.Extends nextRegs.circ := eWV.trans (wrEn.ext.trans nextRegs.ext)
  have eDecNR : dec.circ.Extends nextRegs.circ := hExtDec.trans eNR
  obtain ⟨gH1⟩ : Nonempty _ := ⟨cGate nextRegs.circ wHalted (wPc (Fin.last prog.length))
    (by have := eNR.1; omega) (by have := hwPc (Fin.last prog.length); have := eNR.1; omega)
    (fun x => (eNR.2 x _ hwHalted).trans (hsHalted x))
    (fun x => (eNR.2 x _ (hwPc _)).trans (hsPc x _)) (· || ·)⟩
  have eDecH1 : dec.circ.Extends gH1.circ := eDecNR.trans gH1.ext
  obtain ⟨gH2⟩ : Nonempty _ := ⟨cGate gH1.circ (dec.wOpFlag 10) (dec.wOpFlag 11)
    (by have := dec.hwOpFlag 10; have := eDecH1.1; omega)
    (by have := dec.hwOpFlag 11; have := eDecH1.1; omega)
    (fun x => (eDecH1.2 x _ (dec.hwOpFlag 10)).trans (dec.heOpFlag x 10))
    (fun x => (eDecH1.2 x _ (dec.hwOpFlag 11)).trans (dec.heOpFlag x 11)) (· || ·)⟩
  obtain ⟨nextHalted⟩ : Nonempty _ := ⟨cGate gH2.circ gH1.wire gH2.wire
    (by have := gH1.hwire; have := gH2.ext.1; omega) gH2.hwire
    (fun x => (gH2.ext.2 x _ gH1.hwire).trans (gH1.heval x)) gH2.heval (· || ·)⟩
  have eNH : cCur.Extends nextHalted.circ := eNR.trans (gH1.ext.trans (gH2.ext.trans nextHalted.ext))
  have eDecNH : dec.circ.Extends nextHalted.circ := hExtDec.trans eNH
  -- `nextAccepted = (!h && op10) || (!(!h && (op11 || isLast)) && accepted)`
  obtain ⟨gA1⟩ : Nonempty _ := ⟨cGate nextHalted.circ wHalted (dec.wOpFlag 10)
    (by have := eNH.1; omega) (by have := dec.hwOpFlag 10; have := eDecNH.1; omega)
    (fun x => (eNH.2 x _ hwHalted).trans (hsHalted x))
    (fun x => (eDecNH.2 x _ (dec.hwOpFlag 10)).trans (dec.heOpFlag x 10)) (fun h f => !h && f)⟩
  have eA1 : cCur.Extends gA1.circ := eNH.trans gA1.ext
  have eDecA1 : dec.circ.Extends gA1.circ := hExtDec.trans eA1
  obtain ⟨gA2⟩ : Nonempty _ := ⟨cGate gA1.circ (dec.wOpFlag 11) (wPc (Fin.last prog.length))
    (by have := dec.hwOpFlag 11; have := eDecA1.1; omega)
    (by have := hwPc (Fin.last prog.length); have := eA1.1; omega)
    (fun x => (eDecA1.2 x _ (dec.hwOpFlag 11)).trans (dec.heOpFlag x 11))
    (fun x => (eA1.2 x _ (hwPc _)).trans (hsPc x _)) (· || ·)⟩
  have eA2 : cCur.Extends gA2.circ := eA1.trans gA2.ext
  obtain ⟨gA3⟩ : Nonempty _ := ⟨cGate gA2.circ wHalted gA2.wire
    (by have := eA2.1; omega) gA2.hwire
    (fun x => (eA2.2 x _ hwHalted).trans (hsHalted x)) gA2.heval (fun h f => !h && f)⟩
  have eA3 : cCur.Extends gA3.circ := eA2.trans gA3.ext
  obtain ⟨gA4⟩ : Nonempty _ := ⟨cGate gA3.circ gA3.wire wAccepted
    gA3.hwire (by have := eA3.1; omega)
    gA3.heval (fun x => (eA3.2 x _ hwAccepted).trans (hsAccepted x)) (fun clr acc => !clr && acc)⟩
  have eA1toA4 : gA1.circ.Extends gA4.circ := gA2.ext.trans (gA3.ext.trans gA4.ext)
  obtain ⟨nextAccepted⟩ : Nonempty _ := ⟨cGate gA4.circ gA1.wire gA4.wire
    (by have := gA1.hwire; have := eA1toA4.1; omega) gA4.hwire
    (fun x => (eA1toA4.2 x _ gA1.hwire).trans (gA1.heval x)) gA4.heval (· || ·)⟩
  have eNHtoNA : nextHalted.circ.Extends nextAccepted.circ :=
    gA1.ext.trans (eA1toA4.trans nextAccepted.ext)
  have eNA : cCur.Extends nextAccepted.circ := eNH.trans eNHtoNA
  have eDecNA : dec.circ.Extends nextAccepted.circ := hExtDec.trans eNA
  obtain ⟨coinUsed⟩ : Nonempty _ := ⟨cGate nextAccepted.circ wHalted (dec.wOpFlag 9)
    (by have := eNA.1; omega) (by have := dec.hwOpFlag 9; have := eDecNA.1; omega)
    (fun x => (eNA.2 x _ hwHalted).trans (hsHalted x))
    (fun x => (eDecNA.2 x _ (dec.hwOpFlag 9)).trans (dec.heOpFlag x 9)) (fun h f => !h && f)⟩
  have eCU : cCur.Extends coinUsed.circ := eNA.trans coinUsed.ext
  have eDecCU : dec.circ.Extends coinUsed.circ := hExtDec.trans eCU
  obtain ⟨isLoadMem⟩ : Nonempty _ := ⟨cGate coinUsed.circ wHalted (dec.wOpFlag 1)
    (by have := eCU.1; omega) (by have := dec.hwOpFlag 1; have := eDecCU.1; omega)
    (fun x => (eCU.2 x _ hwHalted).trans (hsHalted x))
    (fun x => (eDecCU.2 x _ (dec.hwOpFlag 1)).trans (dec.heOpFlag x 1)) (fun h f => !h && f)⟩
  have eLM : cCur.Extends isLoadMem.circ := eCU.trans isLoadMem.ext
  have eDecLM : dec.circ.Extends isLoadMem.circ := hExtDec.trans eLM
  obtain ⟨memWr⟩ : Nonempty _ := ⟨cGate isLoadMem.circ wHalted (dec.wOpFlag 2)
    (by have := eLM.1; omega) (by have := dec.hwOpFlag 2; have := eDecLM.1; omega)
    (fun x => (eLM.2 x _ hwHalted).trans (hsHalted x))
    (fun x => (eDecLM.2 x _ (dec.hwOpFlag 2)).trans (dec.heOpFlag x 2)) (fun h f => !h && f)⟩
  obtain ⟨memAct⟩ : Nonempty _ := ⟨cGate memWr.circ isLoadMem.wire memWr.wire
    (by have := isLoadMem.hwire; have := memWr.ext.1; omega) memWr.hwire
    (fun x => (memWr.ext.2 x _ isLoadMem.hwire).trans (isLoadMem.heval x)) memWr.heval (· || ·)⟩
  have eFlags : cCur.Extends memAct.circ := eLM.trans (memWr.ext.trans memAct.ext)
  have eDecFlags : dec.circ.Extends memAct.circ := hExtDec.trans eFlags
  obtain ⟨memAddr⟩ := cBuildVec_ex memAct.circ w 1
    (fun x j => (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memAddr.getLsbD j.1)
    (fun j c' hext => by
      obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' memAct.wire (dec.wValA j)
        (by have := memAct.hwire; have := hext.1; omega)
        (by have := dec.hwValA j; have := eDecFlags.1; have := hext.1; omega)
        (fun x => (hext.2 x _ memAct.hwire).trans (memAct.heval x))
        (fun x => ((eDecFlags.trans hext).2 x _ (dec.hwValA j)).trans (dec.heValA x j)) (· && ·)⟩
      exact ⟨{
        circ := g.circ, wire := g.wire, ext := g.ext, hbound := g.hbound, hwire := g.hwire
        heval := fun x => by rw [g.heval x]; exact (cpuStep_mem_eq prog (sSpec x) (coinSpec x) (readSpec x) j).1.symm }⟩)
  have eMWtoMA : memWr.circ.Extends memAddr.circ := memAct.ext.trans memAddr.ext
  have eLMtoMA : isLoadMem.circ.Extends memAddr.circ := memWr.ext.trans eMWtoMA
  have eMA : cCur.Extends memAddr.circ := eFlags.trans memAddr.ext
  have eDecMA : dec.circ.Extends memAddr.circ := hExtDec.trans eMA
  obtain ⟨memVal⟩ := cBuildVec_ex memAddr.circ w 3
    (fun x j => (cpuStep prog (sSpec x) (coinSpec x) (readSpec x)).memVal.getLsbD j.1)
    (fun j c' hext => by
      obtain ⟨g1⟩ : Nonempty _ := ⟨cGate c' memWr.wire (dec.wValB j)
        (by have := memWr.hwire; have := eMWtoMA.1; have := hext.1; omega)
        (by have := dec.hwValB j; have := eDecMA.1; have := hext.1; omega)
        (fun x => ((eMWtoMA.trans hext).2 x _ memWr.hwire).trans (memWr.heval x))
        (fun x => ((eDecMA.trans hext).2 x _ (dec.hwValB j)).trans (dec.heValB x j)) (· && ·)⟩
      obtain ⟨g2⟩ : Nonempty _ := ⟨cGate g1.circ isLoadMem.wire (wReadVal j)
        (by have := isLoadMem.hwire; have := eLMtoMA.1; have := hext.1; have := g1.ext.1; omega)
        (by have := hwReadVal j; have := eMA.1; have := hext.1; have := g1.ext.1; omega)
        (fun x => ((eLMtoMA.trans (hext.trans g1.ext)).2 x _ isLoadMem.hwire).trans (isLoadMem.heval x))
        (fun x => ((eMA.trans (hext.trans g1.ext)).2 x _ (hwReadVal j)).trans (hsReadVal x j)) (· && ·)⟩
      obtain ⟨g3⟩ : Nonempty _ := ⟨cGate g2.circ g1.wire g2.wire
        (by have := g1.hwire; have := g2.ext.1; omega) g2.hwire
        (fun x => (g2.ext.2 x _ g1.hwire).trans (g1.heval x)) g2.heval (· || ·)⟩
      exact ⟨{
        circ := g3.circ, wire := g3.wire, ext := g1.ext.trans (g2.ext.trans g3.ext)
        hbound := by have := g1.hbound; have := g2.hbound; have := g3.hbound; omega
        hwire := g3.hwire
        heval := fun x => by rw [g3.heval x]; exact (cpuStep_mem_eq prog (sSpec x) (coinSpec x) (readSpec x) j).2.symm }⟩)
  have eMV : cCur.Extends memVal.circ := eMA.trans memVal.ext
  have eALUMV : alu.circ.Extends memVal.circ :=
    wv.ext.trans (wrEn.ext.trans (nextRegs.ext.trans (gH1.ext.trans (gH2.ext.trans (nextHalted.ext.trans
      (eNHtoNA.trans (coinUsed.ext.trans (isLoadMem.ext.trans (eLMtoMA.trans memVal.ext)))))))))
  obtain ⟨nextPc⟩ := cRamNextPc_ex prog memVal.circ (sSpec := sSpec) (coinSpec := coinSpec) (readSpec := readSpec)
    wPc wHalted alu.wLt
    (fun k => by have := hwPc k; have := eMV.1; omega)
    (by have := eMV.1; omega) (by have := alu.hwLt; have := eALUMV.1; omega)
    (fun x k => by rw [eMV.2 x _ (hwPc k), hsPc x k])
    (fun x => by rw [eMV.2 x _ hwHalted, hsHalted x])
    (fun x => by rw [eALUMV.2 x _ alu.hwLt, alu.heLt x])
  have ePostMA : memAct.circ.Extends nextPc.circ := memAddr.ext.trans (memVal.ext.trans nextPc.ext)
  have ePostMW : memWr.circ.Extends nextPc.circ := memAct.ext.trans ePostMA
  have ePostLM : isLoadMem.circ.Extends nextPc.circ := memWr.ext.trans ePostMW
  have ePostCU : coinUsed.circ.Extends nextPc.circ := isLoadMem.ext.trans ePostLM
  have ePostNA : nextAccepted.circ.Extends nextPc.circ := coinUsed.ext.trans ePostCU
  have ePostNH : nextHalted.circ.Extends nextPc.circ := eNHtoNA.trans ePostNA
  have ePostNR : nextRegs.circ.Extends nextPc.circ := gH1.ext.trans (gH2.ext.trans (nextHalted.ext.trans ePostNH))
  exact ⟨{
    circ := nextPc.circ
    ext := eMV.trans nextPc.ext
    hbound := by
      have := alu.hbound; have := wv.hbound; have := wrEn.hbound; have := nextRegs.hbound
      have := gH1.hbound; have := gH2.hbound; have := nextHalted.hbound
      have := gA1.hbound; have := gA2.hbound; have := gA3.hbound; have := gA4.hbound; have := nextAccepted.hbound
      have := coinUsed.hbound; have := isLoadMem.hbound; have := memWr.hbound; have := memAct.hbound
      have := memAddr.hbound; have := memVal.hbound; have := nextPc.hbound
      have hww : 10 * w * w ≤ 12 * w * w := by
        rw [mul_assoc 10, mul_assoc 12]; exact Nat.mul_le_mul_right _ (by decide)
      omega
    wNextPc := nextPc.wires
    wNextRegs := fun r j => nextRegs.wires ⟨r.1 * w + j.1, by
      calc r.1 * w + j.1 < r.1 * w + w := Nat.add_lt_add_left j.2 _
        _ = (r.1 + 1) * w := by ring
        _ ≤ 8 * w := Nat.mul_le_mul_right w r.2⟩
    wNextHalted := nextHalted.wire, wNextAccepted := nextAccepted.wire, wCoinUsed := coinUsed.wire
    wMemAct := memAct.wire, wMemWr := memWr.wire, wIsLoadMem := isLoadMem.wire
    wMemAddr := memAddr.wires, wMemVal := memVal.wires
    hwNextPc := nextPc.hwires
    hwNextRegs := fun r j => by
      have := nextRegs.hwires ⟨r.1 * w + j.1, by
        calc r.1 * w + j.1 < r.1 * w + w := Nat.add_lt_add_left j.2 _
          _ = (r.1 + 1) * w := by ring
          _ ≤ 8 * w := Nat.mul_le_mul_right w r.2⟩
      have := ePostNR.1; omega
    hwNextHalted := by have := nextHalted.hwire; have := ePostNH.1; omega
    hwNextAccepted := by have := nextAccepted.hwire; have := ePostNA.1; omega
    hwCoinUsed := by have := coinUsed.hwire; have := ePostCU.1; omega
    hwMemAct := by have := memAct.hwire; have := ePostMA.1; omega
    hwMemWr := by have := memWr.hwire; have := ePostMW.1; omega
    hwIsLoadMem := by have := isLoadMem.hwire; have := ePostLM.1; omega
    hwMemAddr := fun j => by have := memAddr.hwires j; have := memVal.ext.1; have := nextPc.ext.1; omega
    hwMemVal := fun j => by have := memVal.hwires j; have := nextPc.ext.1; omega
    heNextPc := nextPc.heval
    heNextRegs := fun x r j => by
      rw [ePostNR.2 x _ (nextRegs.hwires _), nextRegs.heval x _]
      have hwpos : 0 < w := by have := j.2; omega
      have hdiv : (r.1 * w + j.1) / w = r.1 := by
        rw [mul_comm r.1 w, Nat.mul_add_div hwpos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (r.1 * w + j.1) % w = j.1 := by
        rw [mul_comm r.1 w, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      dsimp only
      simp_rw [hdiv, hmod]
    heNextHalted := fun x => by
      rw [ePostNH.2 x _ nextHalted.hwire, nextHalted.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).1.symm
    heNextAccepted := fun x => by
      rw [ePostNA.2 x _ nextAccepted.hwire, nextAccepted.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).2.1.symm
    heCoinUsed := fun x => by
      rw [ePostCU.2 x _ coinUsed.hwire, coinUsed.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).2.2.1.symm
    heMemAct := fun x => by
      rw [ePostMA.2 x _ memAct.hwire, memAct.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).2.2.2.2.2.symm
    heMemWr := fun x => by
      rw [ePostMW.2 x _ memWr.hwire, memWr.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).2.2.2.2.1.symm
    heIsLoadMem := fun x => by
      rw [ePostLM.2 x _ isLoadMem.hwire, isLoadMem.heval x]
      exact (cpuStep_flags_eq prog (sSpec x) (coinSpec x) (readSpec x)).2.2.2.1.symm
    heMemAddr := fun x j => by
      rw [(memVal.ext.trans nextPc.ext).2 x _ (memAddr.hwires j), memAddr.heval x j]
    heMemVal := fun x j => by
      rw [nextPc.ext.2 x _ (memVal.hwires j), memVal.heval x j] }⟩


/-! ## Section 7: Carry Masks & Batcher Bitonic Sorting Network -/

/-! ### Carry masks and `lowestOne` -/

def carryMask {ν : ℕ} (k : Fin ν) : Fin ν → Bool :=
  fun j => decide (j.1 ≤ k.1)

def bitonicMask {ν : ℕ} (q : Fin ν) : Fin ν → Bool :=
  fun j => decide (j = q)

def lowestOne : {ν : ℕ} → (Fin ν → Bool) → Option (Fin ν)
  | 0, _ => none
  | _ + 1, y =>
      if y 0 then some 0
      else (lowestOne (fun j => y j.succ)).map Fin.succ

lemma bitsToNat_succ_eq {ν : ℕ} (y : Fin (ν + 1) → Bool) :
    bitsToNat y = (if y 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin ν => y j.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hy : y j.succ = true <;> simp [hy, pow_succ, mul_comm]

lemma lowestOne_eq_none_iff {ν : ℕ} (y : Fin ν → Bool) :
    lowestOne y = none ↔ bitsToNat y = 0 := by
  induction ν with
  | zero => simp [lowestOne, bitsToNat]
  | succ ν ih =>
      rw [bitsToNat_succ_eq]
      unfold lowestOne
      cases hy0 : y 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Option.map_eq_none_iff]
        rw [ih (fun j => y j.succ)]
        omega
      · simp only [↓reduceIte, reduceCtorEq, false_iff]
        omega

lemma lowestOne_carry_add_one {ν : ℕ} (y : Fin ν → Bool) (k : Fin ν)
    (hk : lowestOne y = some k) :
    bitsToNat (fun j => xor (y j) (carryMask k j)) + 1 = bitsToNat y := by
  induction ν with
  | zero => exact Fin.elim0 k
  | succ ν ih =>
      rw [bitsToNat_succ_eq, bitsToNat_succ_eq]
      unfold lowestOne at hk
      cases hy0 : y 0
      · rw [hy0, if_neg Bool.false_ne_true] at hk
        cases htail : lowestOne (fun j : Fin ν => y j.succ) with
        | none => rw [htail] at hk; simp at hk
        | some k' =>
            rw [htail] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            subst hk
            have hc0 : carryMask k'.succ 0 = true := by simp [carryMask]
            have hcs : ∀ j : Fin ν, carryMask k'.succ j.succ = carryMask k' j := by
              intro j; simp [carryMask]
            simp only [hc0, Bool.false_xor, ↓reduceIte, Bool.false_eq_true, zero_add, hcs]
            have hih := ih (fun j : Fin ν => y j.succ) k' htail
            omega
      · rw [hy0, if_pos rfl, Option.some.injEq] at hk
        subst hk
        have hc0 : carryMask (0 : Fin (ν + 1)) 0 = true := by simp [carryMask]
        have hcs : ∀ j : Fin ν, carryMask (0 : Fin (ν + 1)) j.succ = false := by
          intro j; simp [carryMask]
        simp [hc0, hcs]
        omega

/-! ### Batcher's Bitonic Sorting Network -/

def bitonicInner (ν : ℕ) (p : Fin ν) : ℕ → List (Fin ν × Fin ν)
  | 0 => []
  | r + 1 =>
      if h : r < ν then (p, ⟨r, h⟩) :: bitonicInner ν p r
      else bitonicInner ν p r

def bitonicStages (ν : ℕ) : List (Fin ν × Fin ν) :=
  (List.finRange ν).flatMap (fun p => bitonicInner ν p (p.1 + 1))

lemma bitonicInner_length_le (ν : ℕ) (p : Fin ν) (m : ℕ) :
    (bitonicInner ν p m).length ≤ m := by
  induction m with
  | zero => simp [bitonicInner]
  | succ m ih =>
      unfold bitonicInner
      split_ifs
      · simp only [List.length_cons]; omega
      · omega

lemma bitonicStages_length_le (ν : ℕ) :
    (bitonicStages ν).length ≤ ν * ν := by
  unfold bitonicStages
  rw [List.length_flatMap]
  have hsum : ∀ l : List (Fin ν),
      (l.map (fun p => (bitonicInner ν p (p.1 + 1)).length)).sum ≤
      (l.map (fun _ => ν)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha : (bitonicInner ν a (a.1 + 1)).length ≤ ν :=
          (bitonicInner_length_le ν a (a.1 + 1)).trans a.2
        omega
  exact (hsum (List.finRange ν)).trans (by simp [List.sum_replicate])

lemma bitonicInner_mem_le {ν : ℕ} {p : Fin ν} {m : ℕ} {pq : Fin ν × Fin ν}
    (hm : pq ∈ bitonicInner ν p m) : pq.1 = p ∧ pq.2.1 < m := by
  induction m with
  | zero => simp [bitonicInner] at hm
  | succ m ih =>
      unfold bitonicInner at hm
      split_ifs at hm with h
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact ⟨rfl, Nat.lt_succ_self _⟩
        · have ⟨h1, h2⟩ := ih hm'
          exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · have ⟨h1, h2⟩ := ih hm
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩

lemma bitonicStages_mem_le {ν : ℕ} {pq : Fin ν × Fin ν}
    (hm : pq ∈ bitonicStages ν) : pq.2.1 ≤ pq.1.1 := by
  unfold bitonicStages at hm
  rw [List.mem_flatMap] at hm
  rcases hm with ⟨p, _, hpq⟩
  have ⟨h1, h2⟩ := bitonicInner_mem_le hpq
  rw [h1]; omega

/-- Sorting direction of Batcher pass `p` at row `x`. -/
def bitonicAsc (ν : ℕ) (p : Fin ν) (x : Fin ν → Bool) : Bool :=
  if h : p.1 + 1 < ν then !(x ⟨p.1 + 1, h⟩) else true

lemma bitonicAsc_xor_mask {ν : ℕ} (p q : Fin ν) (hq : q.1 ≤ p.1) (x : Fin ν → Bool) :
    bitonicAsc ν p (fun j => xor (x j) (bitonicMask q j)) = bitonicAsc ν p x := by
  unfold bitonicAsc bitonicMask
  split_ifs with h
  · have hne : (⟨p.1 + 1, h⟩ : Fin ν) ≠ q := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [hne]
  · rfl

/-- Single Batcher comparator stage `(p, q)` on arbitrary record array `f : (Fin ν → Bool) → α`. -/
def bitonicStep {ν : ℕ} {α : Type} (key : α → ℕ) (pq : Fin ν × Fin ν)
    (f : (Fin ν → Bool) → α) (x : Fin ν → Bool) : α :=
  let p := pq.1
  let q := pq.2
  let asc := bitonicAsc ν p x
  let partner : Fin ν → Bool := fun j => xor (x j) (bitonicMask q j)
  let loVal := if x q then f partner else f x
  let hiVal := if x q then f x else f partner
  let swap := if asc then decide (key hiVal < key loVal) else decide (key loVal < key hiVal)
  if x q then (if swap then loVal else hiVal) else (if swap then hiVal else loVal)

/-- Apply a list of Batcher stages sequentially. -/
def bitonicRun {ν : ℕ} {α : Type} (key : α → ℕ) (stages : List (Fin ν × Fin ν))
    (f : (Fin ν → Bool) → α) : (Fin ν → Bool) → α :=
  stages.foldl (fun cur pq => bitonicStep key pq cur) f

/-- Full Batcher bitonic sort on `2^ν` rows. -/
def bitonicSort {ν : ℕ} {α : Type} (key : α → ℕ) (f : (Fin ν → Bool) → α) : (Fin ν → Bool) → α :=
  bitonicRun key (bitonicStages ν) f

lemma xor_bitonicMask_invol {ν : ℕ} (q : Fin ν) (x : Fin ν → Bool) :
    (fun j => xor (xor (x j) (bitonicMask q j)) (bitonicMask q j)) = x := by
  funext j; cases x j <;> cases bitonicMask q j <;> rfl

lemma bitonicStep_perm {ν : ℕ} {α : Type} (key : α → ℕ) (pq : Fin ν × Fin ν)
    (hq : pq.2.1 ≤ pq.1.1) (f : (Fin ν → Bool) → α) :
    ∃ π : (Fin ν → Bool) ≃ (Fin ν → Bool), bitonicStep key pq f = f ∘ π := by
  let p := pq.1
  let q := pq.2
  let partner (x : Fin ν → Bool) : Fin ν → Bool := fun j => xor (x j) (bitonicMask q j)
  have hpart_invol : ∀ x, partner (partner x) = x := xor_bitonicMask_invol q
  have hpart_q : ∀ x, partner x q = !(x q) := by
    intro x; simp [partner, bitonicMask]
  let swapAt (x : Fin ν → Bool) : Bool :=
    let loVal := if x q then f (partner x) else f x
    let hiVal := if x q then f x else f (partner x)
    if bitonicAsc ν p x then decide (key hiVal < key loVal) else decide (key loVal < key hiVal)
  have hswap_symm : ∀ x, swapAt (partner x) = swapAt x := by
    intro x
    dsimp only [swapAt]
    rw [bitonicAsc_xor_mask p q hq x, hpart_q x, hpart_invol x]
    cases x q <;> rfl
  let fwd (x : Fin ν → Bool) : Fin ν → Bool := if swapAt x then partner x else x
  have hinv : ∀ x, fwd (fwd x) = x := by
    intro x
    dsimp only [fwd]
    cases hs : swapAt x
    · simp [hs]
    · simp [hswap_symm x, hs, hpart_invol x]
  refine ⟨⟨fwd, fwd, hinv, hinv⟩, ?_⟩
  funext x
  change bitonicStep key pq f x = f (fwd x)
  unfold bitonicStep
  dsimp only [fwd, swapAt, partner, p, q]
  by_cases hxq : x pq.2 = true
  · simp only [hxq]
    split_ifs <;> rfl
  · simp only [hxq]
    split_ifs <;> rfl

lemma bitonicRun_perm {ν : ℕ} {α : Type} (key : α → ℕ) (stages : List (Fin ν × Fin ν))
    (hstages : ∀ pq ∈ stages, pq.2.1 ≤ pq.1.1) (f : (Fin ν → Bool) → α) :
    ∃ π : (Fin ν → Bool) ≃ (Fin ν → Bool), bitonicRun key stages f = f ∘ π := by
  induction stages generalizing f with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons pq rest ih =>
      obtain ⟨π1, h1⟩ := bitonicStep_perm key pq (hstages pq (by simp)) f
      obtain ⟨π2, h2⟩ := ih (fun s hs => hstages s (by simp [hs])) (bitonicStep key pq f)
      refine ⟨π2.trans π1, ?_⟩
      change bitonicRun key rest (bitonicStep key pq f) = f ∘ (π2.trans π1)
      rw [h2, h1]; rfl

lemma bitonicSort_perm {ν : ℕ} {α : Type} (key : α → ℕ) (f : (Fin ν → Bool) → α) :
    ∃ π : (Fin ν → Bool) ≃ (Fin ν → Bool), bitonicSort key f = f ∘ π :=
  bitonicRun_perm key (bitonicStages ν) (fun _ hm => bitonicStages_mem_le hm) f

/-- Threshold map for the 0-1 principle. -/
def boolKey (b : Bool) : ℕ := if b then 1 else 0

lemma bitonicStep_thresh {ν : ℕ} {α : Type} (key : α → ℕ) (T : ℕ) (pq : Fin ν × Fin ν)
    (f : (Fin ν → Bool) → α) (x : Fin ν → Bool) :
    decide (T ≤ key (bitonicStep key pq f x)) =
      bitonicStep boolKey pq (fun y => decide (T ≤ key (f y))) x := by
  have haux : ∀ (a b : α) (asc isHi : Bool),
      let lo := if isHi then b else a
      let hi := if isHi then a else b
      let swap := if asc then decide (key hi < key lo) else decide (key lo < key hi)
      let res := if isHi then (if swap then lo else hi) else (if swap then hi else lo)
      let loB := if isHi then decide (T ≤ key b) else decide (T ≤ key a)
      let hiB := if isHi then decide (T ≤ key a) else decide (T ≤ key b)
      let swapB := if asc then decide (boolKey hiB < boolKey loB) else decide (boolKey loB < boolKey hiB)
      decide (T ≤ key res) =
        if isHi then (if swapB then loB else hiB) else (if swapB then hiB else loB) := by
    intro a b asc isHi
    dsimp only
    cases isHi <;> cases asc <;> by_cases ha : T ≤ key a <;> by_cases hb : T ≤ key b
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      boolKey]
    all_goals split_ifs <;> simp_all <;> omega
  exact haux (f x) (f (fun j => xor (x j) (bitonicMask pq.2 j))) (bitonicAsc ν pq.1 x) (x pq.2)

lemma bitonicRun_thresh {ν : ℕ} {α : Type} (key : α → ℕ) (T : ℕ)
    (stages : List (Fin ν × Fin ν)) (f : (Fin ν → Bool) → α) :
    (fun x => decide (T ≤ key (bitonicRun key stages f x))) =
      bitonicRun boolKey stages (fun y => decide (T ≤ key (f y))) := by
  induction stages generalizing f with
  | nil => rfl
  | cons pq rest ih =>
      change (fun x => decide (T ≤ key (bitonicRun key rest (bitonicStep key pq f) x))) =
        bitonicRun boolKey rest (bitonicStep boolKey pq (fun y => decide (T ≤ key (f y))))
      rw [ih (bitonicStep key pq f)]
      congr 1
      funext x
      exact bitonicStep_thresh key T pq f x

/-! ### 0-1 Bitonic Split, Merge, and Sort -/

/-- A Boolean array of length `n` is 0-1 bitonic if it equals `b` on a single interval `[l, r)` and `!b` outside. -/
def IsBitonic01 (n : ℕ) (s : Fin n → Bool) : Prop :=
  ∃ (b : Bool) (l r : ℕ), l ≤ r ∧ r ≤ n ∧ ∀ i : Fin n, s i = if l ≤ i.1 ∧ i.1 < r then b else !b

/-- Monotone Boolean array (`asc = true`: `false* true*`; `asc = false`: `true* false*`). -/
def IsMono01 (asc : Bool) (n : ℕ) (s : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.1 ≤ j.1 → if asc then (s i = true → s j = true) else (s j = true → s i = true)

lemma isBitonic01_not {n : ℕ} {s : Fin n → Bool} (h : IsBitonic01 n s) :
    IsBitonic01 n (fun i => !s i) := by
  rcases h with ⟨b, l, r, hlr, hrn, hs⟩
  refine ⟨!b, l, r, hlr, hrn, fun i => ?_⟩
  dsimp only; rw [hs i]; split_ifs <;> simp

lemma isBitonic01_const (n : ℕ) (c : Bool) : IsBitonic01 n (fun _ => c) :=
  ⟨c, 0, n, Nat.zero_le _, le_rfl, fun i => by simp [i.2]⟩

lemma isMono01_true_iff {n : ℕ} (s : Fin n → Bool) :
    IsMono01 true n s ↔ ∃ a ≤ n, ∀ i : Fin n, s i = decide (a ≤ i.1) := by
  constructor
  · intro h
    by_cases hex : ∃ i : Fin n, s i = true
    · classical
      let a := Nat.find (show ∃ k, ∃ hk : k < n, s ⟨k, hk⟩ = true from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      have ha_spec := Nat.find_spec (show ∃ k, ∃ hk : k < n, s ⟨k, hk⟩ = true from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      rcases ha_spec with ⟨han, hsa⟩
      refine ⟨a, le_of_lt han, fun i => ?_⟩
      by_cases hle : a ≤ i.1
      · rw [decide_eq_true hle]
        exact h ⟨a, han⟩ i hle hsa
      · rw [decide_eq_false hle]
        cases hsi : s i
        · rfl
        · exfalso
          have := Nat.find_min (show ∃ k, ∃ hk : k < n, s ⟨k, hk⟩ = true from
            let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩) (show i.1 < a by omega)
          exact this ⟨i.2, hsi⟩
    · refine ⟨n, le_rfl, fun i => ?_⟩
      rw [decide_eq_false (by have := i.2; omega)]
      cases hsi : s i
      · rfl
      · exact absurd ⟨i, hsi⟩ hex
  · rintro ⟨a, _, hs⟩ i j hij hsi
    rw [hs i, decide_eq_true_eq] at hsi
    rw [hs j, decide_eq_true (le_trans hsi hij)]

lemma isMono01_false_iff {n : ℕ} (s : Fin n → Bool) :
    IsMono01 false n s ↔ ∃ b ≤ n, ∀ i : Fin n, s i = decide (i.1 < b) := by
  constructor
  · intro h
    have hnot : IsMono01 true n (fun i => !s i) := by
      intro i j hij
      simp only [↓reduceIte]
      intro hni
      cases hsi : s i
      · cases hsj : s j
        · rfl
        · have := h i j hij
          simp only [Bool.false_eq_true, ↓reduceIte] at this
          have := this hsj; rw [hsi] at this; exact Bool.noConfusion this
      · rw [hsi] at hni; exact Bool.noConfusion hni
    rcases (isMono01_true_iff _).mp hnot with ⟨b, hbn, hb⟩
    refine ⟨b, hbn, fun i => ?_⟩
    have hi := hb i
    by_cases hlt : i.1 < b
    · rw [decide_eq_false (by omega)] at hi
      rw [decide_eq_true hlt]; cases hsi : s i <;> simp_all
    · rw [decide_eq_true (by omega)] at hi
      rw [decide_eq_false hlt]; cases hsi : s i <;> simp_all
  · rintro ⟨b, _, hs⟩ i j hij hsj
    rw [hs j, decide_eq_true_eq] at hsj
    rw [hs i, decide_eq_true (lt_of_le_of_lt hij hsj)]

lemma isMono01_concat_bitonic {m : ℕ} (s : Fin (m + m) → Bool)
    (hlo : IsMono01 true m (fun i => s ⟨i.1, by omega⟩))
    (hhi : IsMono01 false m (fun i => s ⟨i.1 + m, by omega⟩)) :
    IsBitonic01 (m + m) s := by
  rcases (isMono01_true_iff _).mp hlo with ⟨a, ham, ha⟩
  rcases (isMono01_false_iff _).mp hhi with ⟨b, hbm, hb⟩
  refine ⟨true, a, m + b, by omega, by omega, fun i => ?_⟩
  by_cases him : i.1 < m
  · have hi := ha ⟨i.1, him⟩
    dsimp only at hi
    rw [hi]
    by_cases hle : a ≤ i.1
    · rw [decide_eq_true hle, if_pos ⟨hle, by omega⟩]
    · rw [decide_eq_false hle, if_neg (by omega)]; rfl
  · have hi := hb ⟨i.1 - m, by omega⟩
    have heq : (⟨i.1 - m + m, by omega⟩ : Fin (m + m)) = i := Fin.ext (by dsimp; omega)
    dsimp only at hi; rw [heq] at hi
    rw [hi]
    by_cases hlt : i.1 - m < b
    · rw [decide_eq_true hlt, if_pos ⟨by omega, by omega⟩]
    · rw [decide_eq_false hlt, if_neg (by omega)]; rfl

lemma bitonicSplit01_true {m : ℕ} (s : Fin (m + m) → Bool) (l r : ℕ)
    (hlr : l ≤ r) (hrm : r ≤ m + m)
    (hs : ∀ i : Fin (m + m), s i = if l ≤ i.1 ∧ i.1 < r then true else false) :
    let sMin : Fin m → Bool := fun i => s ⟨i.1, by omega⟩ && s ⟨i.1 + m, by omega⟩
    let sMax : Fin m → Bool := fun i => s ⟨i.1, by omega⟩ || s ⟨i.1 + m, by omega⟩
    IsBitonic01 m sMin ∧ IsBitonic01 m sMax ∧
      ((∀ i, sMin i = false) ∨ (∀ i, sMax i = true)) := by
  intro sMin sMax
  by_cases hlen : r - l ≤ m
  · have hminF : ∀ i : Fin m, sMin i = false := by
      intro i; dsimp only [sMin]
      rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]
      dsimp only
      split_ifs; all_goals (try simp); all_goals omega
    refine ⟨by simpa [show sMin = fun _ => false from funext hminF] using isBitonic01_const m false, ?_, Or.inl hminF⟩
    by_cases hr : r ≤ m
    · refine ⟨true, l, r, hlr, hr, fun i => ?_⟩
      dsimp only [sMax]; rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]; dsimp only
      have h1 : ¬ (l ≤ i.1 + m ∧ i.1 + m < r) := by omega
      rw [if_neg h1, Bool.or_false]; rfl
    · by_cases hl : m ≤ l
      · refine ⟨true, l - m, r - m, by omega, by omega, fun i => ?_⟩
        dsimp only [sMax]; rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]; dsimp only
        have h1 : ¬ (l ≤ i.1 ∧ i.1 < r) := by have := i.2; omega
        rw [if_neg h1, Bool.false_or]
        by_cases h2 : l - m ≤ i.1 ∧ i.1 < r - m
        · rw [if_pos (by omega), if_pos h2]
        · rw [if_neg (by omega), if_neg h2]; rfl
      · refine ⟨false, r - m, l, by omega, by omega, fun i => ?_⟩
        dsimp only [sMax]; rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]; dsimp only
        by_cases h2 : r - m ≤ i.1 ∧ i.1 < l
        · rw [if_neg (by omega), if_neg (by omega), if_pos h2]; rfl
        · rw [if_neg h2]
          have hor : (l ≤ i.1 ∧ i.1 < r) ∨ (l ≤ i.1 + m ∧ i.1 + m < r) := by
            have := i.2; omega
          rcases hor with hA | hB
          · rw [if_pos hA]; rfl
          · rw [if_pos hB]; simp
  · have hmaxT : ∀ i : Fin m, sMax i = true := by
      intro i; dsimp only [sMax]
      rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]; dsimp only
      have hor : (l ≤ i.1 ∧ i.1 < r) ∨ (l ≤ i.1 + m ∧ i.1 + m < r) := by
        have := i.2; omega
      rcases hor with hA | hB
      · rw [if_pos hA]; rfl
      · rw [if_pos hB]; simp
    refine ⟨?_, by simpa [show sMax = fun _ => true from funext hmaxT] using isBitonic01_const m true, Or.inr hmaxT⟩
    refine ⟨true, l, r - m, by omega, by omega, fun i => ?_⟩
    dsimp only [sMin]; rw [hs ⟨i.1, by omega⟩, hs ⟨i.1 + m, by omega⟩]; dsimp only
    by_cases h2 : l ≤ i.1 ∧ i.1 < r - m
    · rw [if_pos (by omega), if_pos (by omega), if_pos h2]; rfl
    · rw [if_neg h2]
      by_cases hA : l ≤ i.1 ∧ i.1 < r
      · rw [if_pos hA, if_neg (by omega)]; rfl
      · rw [if_neg hA]; rfl

lemma bitonicSplit01 {m : ℕ} {s : Fin (m + m) → Bool} (hs : IsBitonic01 (m + m) s) :
    let sMin : Fin m → Bool := fun i => s ⟨i.1, by omega⟩ && s ⟨i.1 + m, by omega⟩
    let sMax : Fin m → Bool := fun i => s ⟨i.1, by omega⟩ || s ⟨i.1 + m, by omega⟩
    IsBitonic01 m sMin ∧ IsBitonic01 m sMax ∧
      ((∀ i, sMin i = false) ∨ (∀ i, sMax i = true)) := by
  rcases hs with ⟨b, l, r, hlr, hrm, hs⟩
  cases b
  · have hns : ∀ i : Fin (m + m), (!s i) = if l ≤ i.1 ∧ i.1 < r then true else false := by
      intro i; rw [hs i]; split_ifs <;> rfl
    have ⟨h1, h2, h3⟩ := bitonicSplit01_true (fun i => !s i) l r hlr hrm hns
    dsimp only at h1 h2 h3
    have heqMin : (fun i : Fin m => s ⟨i.1, by omega⟩ && s ⟨i.1 + m, by omega⟩) =
        fun i => !((!s ⟨i.1, by omega⟩) || (!s ⟨i.1 + m, by omega⟩)) := by
      funext i; cases s ⟨i.1, by omega⟩ <;> cases s ⟨i.1 + m, by omega⟩ <;> rfl
    have heqMax : (fun i : Fin m => s ⟨i.1, by omega⟩ || s ⟨i.1 + m, by omega⟩) =
        fun i => !((!s ⟨i.1, by omega⟩) && (!s ⟨i.1 + m, by omega⟩)) := by
      funext i; cases s ⟨i.1, by omega⟩ <;> cases s ⟨i.1 + m, by omega⟩ <;> rfl
    refine ⟨heqMin ▸ isBitonic01_not h2, heqMax ▸ isBitonic01_not h1, ?_⟩
    rcases h3 with h3a | h3b
    · right; intro i; rw [heqMax]; simp [h3a i]
    · left; intro i; rw [heqMin]; simp [h3b i]
  · exact bitonicSplit01_true s l r hlr hrm hs

/-- Construct a `Fin ν → Bool` from high bits (`≥ k`) of `hi` and low `k` bits of `i < 2^k`. -/
def blockAddr {ν : ℕ} (k : ℕ) (hi : Fin ν → Bool) (i : ℕ) : Fin ν → Bool :=
  fun j => if j.1 < k then i.testBit j.1 else hi j

lemma blockAddr_bit_lt {ν k : ℕ} (hi : Fin ν → Bool) (i : ℕ) (j : Fin ν) (hj : j.1 < k) :
    blockAddr k hi i j = i.testBit j.1 := by
  simp [blockAddr, hj]

lemma blockAddr_bit_ge {ν k : ℕ} (hi : Fin ν → Bool) (i : ℕ) (j : Fin ν) (hj : k ≤ j.1) :
    blockAddr k hi i j = hi j := by
  simp [blockAddr, Nat.not_lt.mpr hj]

lemma blockAddr_xor_bitonicMask_top {ν k : ℕ} (hk : k < ν) (hi : Fin ν → Bool) (i : ℕ)
    (hi_lt : i < 2 ^ k) :
    (fun j : Fin ν => xor (blockAddr (k + 1) hi i j) (bitonicMask ⟨k, hk⟩ j)) =
      blockAddr (k + 1) hi (i + 2 ^ k) := by
  funext j
  unfold blockAddr bitonicMask
  by_cases hjk : j.1 < k
  · have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hlt1 : j.1 < k + 1 := by omega
    rw [if_pos hlt1, if_pos hlt1, decide_eq_false hne, Bool.xor_false]
    have htb : (i + 2 ^ k).testBit j.1 = i.testBit j.1 := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ j.1 * 2 ^ (k - j.1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
      have hpow2 : 2 ∣ 2 ^ (k - j.1) := dvd_pow_self 2 (by omega)
      rcases hpow2 with ⟨q, hq⟩
      rw [hpow, hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.1),
        Nat.and_comm 1, Nat.and_comm 1 (i / 2 ^ j.1), Nat.and_one_is_mod, Nat.and_one_is_mod]
      congr 1; omega
    exact htb.symm
  · by_cases hjeq : j.1 = k
    · have hjfin : j = ⟨k, hk⟩ := Fin.ext hjeq
      have hlt1 : j.1 < k + 1 := by omega
      rw [if_pos hlt1, if_pos hlt1, decide_eq_true hjfin, hjeq]
      have h0 : i.testBit k = false := Nat.testBit_lt_two_pow hi_lt
      have h1 : (i + 2 ^ k).testBit k = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hi_lt]; simp
      rw [h0, h1]; rfl
    · have hge : ¬ (j.1 < k + 1) := by omega
      have hne : j ≠ ⟨k, hk⟩ := fun h => hjeq (congrArg Fin.val h)
      rw [if_neg hge, if_neg hge, decide_eq_false hne, Bool.xor_false]

lemma blockAddr_split_lo {ν k : ℕ} (hk : k < ν) (hi : Fin ν → Bool) (i : ℕ) (hi_lt : i < 2 ^ k) :
    blockAddr (k + 1) hi i = blockAddr k (Function.update hi ⟨k, hk⟩ false) i := by
  funext j
  unfold blockAddr
  by_cases hjk : j.1 < k
  · rw [if_pos (by omega), if_pos hjk]
  · by_cases hjeq : j.1 = k
    · have hjfin : j = ⟨k, hk⟩ := Fin.ext hjeq
      rw [if_pos (by omega), if_neg hjk, hjfin, Function.update_self]
      exact Nat.testBit_lt_two_pow hi_lt
    · have hne : j ≠ ⟨k, hk⟩ := fun h => hjeq (congrArg Fin.val h)
      rw [if_neg (by omega), if_neg hjk, Function.update_of_ne hne]

lemma blockAddr_split_hi {ν k : ℕ} (hk : k < ν) (hi : Fin ν → Bool) (i : ℕ) (hi_lt : i < 2 ^ k) :
    blockAddr (k + 1) hi (i + 2 ^ k) = blockAddr k (Function.update hi ⟨k, hk⟩ true) i := by
  funext j
  unfold blockAddr
  by_cases hjk : j.1 < k
  · rw [if_pos (by omega), if_pos hjk]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ j.1 * 2 ^ (k - j.1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
    have hpow2 : 2 ∣ 2 ^ (k - j.1) := dvd_pow_self 2 (by omega)
    rcases hpow2 with ⟨q, hq⟩
    rw [hpow, hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.1),
      Nat.and_comm 1, Nat.and_comm 1 (i / 2 ^ j.1), Nat.and_one_is_mod, Nat.and_one_is_mod]
    congr 1; omega
  · by_cases hjeq : j.1 = k
    · have hjfin : j = ⟨k, hk⟩ := Fin.ext hjeq
      rw [if_pos (by omega), if_neg hjk, hjfin, Function.update_self]
      dsimp only
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hi_lt]; simp
    · have hne : j ≠ ⟨k, hk⟩ := fun h => hjeq (congrArg Fin.val h)
      rw [if_neg (by omega), if_neg hjk, Function.update_of_ne hne]

lemma bitonicStep_bool_eq {ν : ℕ} (p q : Fin ν) (g : (Fin ν → Bool) → Bool) (x : Fin ν → Bool) :
    let partner : Fin ν → Bool := fun j => xor (x j) (bitonicMask q j)
    let lo := if x q then g partner else g x
    let hi := if x q then g x else g partner
    bitonicStep boolKey (p, q) g x =
      if bitonicAsc ν p x then
        (if x q then (lo || hi) else (lo && hi))
      else
        (if x q then (lo && hi) else (lo || hi)) := by
  unfold bitonicStep boolKey
  dsimp only
  cases bitonicAsc ν p x <;> cases x q <;>
    cases g x <;> cases g (fun j => xor (x j) (bitonicMask q j)) <;> rfl

lemma bitonicAsc_blockAddr {ν k : ℕ} (p : Fin ν) (hk : k ≤ p.1 + 1) (hi : Fin ν → Bool) (i : ℕ) :
    bitonicAsc ν p (blockAddr k hi i) = bitonicAsc ν p hi := by
  unfold bitonicAsc
  split_ifs with h
  · rw [blockAddr_bit_ge hi i ⟨p.1 + 1, h⟩ hk]
  · rfl

lemma bitonicInner_const {ν : ℕ} (p : Fin ν) (m : ℕ) (hm : m ≤ p.1 + 1)
    (hi : Fin ν → Bool) (c : Bool) (g : (Fin ν → Bool) → Bool)
    (hc : ∀ i : Fin (2 ^ m), g (blockAddr m hi i.1) = c) :
    ∀ i : Fin (2 ^ m), bitonicRun boolKey (bitonicInner ν p m) g (blockAddr m hi i.1) = c := by
  induction m generalizing hi g with
  | zero =>
      intro i; simp [bitonicInner, bitonicRun]; exact hc i
  | succ m ih =>
      have hm_lt : m < ν := by have := p.2; omega
      have hinner : bitonicInner ν p (m + 1) = (p, ⟨m, hm_lt⟩) :: bitonicInner ν p m := by
        simp [bitonicInner, hm_lt]
      rw [hinner]
      change ∀ i : Fin (2 ^ (m + 1)),
        bitonicRun boolKey (bitonicInner ν p m) (bitonicStep boolKey (p, ⟨m, hm_lt⟩) g)
          (blockAddr (m + 1) hi i.1) = c
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
      have hstep : ∀ i : Fin (2 ^ (m + 1)),
          bitonicStep boolKey (p, ⟨m, hm_lt⟩) g (blockAddr (m + 1) hi i.1) = c := by
        intro i
        have hpart : ∃ j : Fin (2 ^ (m + 1)),
            (fun r => xor (blockAddr (m + 1) hi i.1 r) (bitonicMask ⟨m, hm_lt⟩ r)) =
              blockAddr (m + 1) hi j.1 := by
          by_cases hilt : i.1 < 2 ^ m
          · exact ⟨⟨i.1 + 2 ^ m, by omega⟩, blockAddr_xor_bitonicMask_top hm_lt hi i.1 hilt⟩
          · have hilt' : i.1 - 2 ^ m < 2 ^ m := by have := i.2; omega
            refine ⟨⟨i.1 - 2 ^ m, by have := i.2; omega⟩, ?_⟩
            have h1 := blockAddr_xor_bitonicMask_top hm_lt hi (i.1 - 2 ^ m) hilt'
            have h2 : i.1 - 2 ^ m + 2 ^ m = i.1 := Nat.sub_add_cancel (Nat.not_lt.mp hilt)
            rw [h2] at h1
            rw [← h1]
            exact xor_bitonicMask_invol ⟨m, hm_lt⟩ _
        rcases hpart with ⟨j, hj⟩
        rw [bitonicStep_bool_eq]
        rw [hj, hc i, hc j]
        cases bitonicAsc ν p (blockAddr (m + 1) hi i.1) <;>
          cases blockAddr (m + 1) hi i.1 ⟨m, hm_lt⟩ <;> cases c <;> rfl
      intro i
      by_cases hilt : i.1 < 2 ^ m
      · rw [blockAddr_split_lo hm_lt hi i.1 hilt]
        exact ih (Nat.le_of_succ_le hm) (Function.update hi ⟨m, hm_lt⟩ false) _
          (fun j => by rw [← blockAddr_split_lo hm_lt hi j.1 j.2]; exact hstep ⟨j.1, by have := j.2; omega⟩)
          ⟨i.1, hilt⟩
      · have hilt' : i.1 - 2 ^ m < 2 ^ m := by have := i.2; omega
        have heq : i.1 = (i.1 - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel (Nat.not_lt.mp hilt)).symm
        rw [heq, blockAddr_split_hi hm_lt hi (i.1 - 2 ^ m) hilt']
        exact ih (Nat.le_of_succ_le hm) (Function.update hi ⟨m, hm_lt⟩ true) _
          (fun j => by rw [← blockAddr_split_hi hm_lt hi j.1 j.2]; exact hstep ⟨j.1 + 2 ^ m, by have := j.2; omega⟩)
          ⟨i.1 - 2 ^ m, hilt'⟩

lemma bitonicMerge01 {ν : ℕ} (p : Fin ν) (m : ℕ) (hm : m ≤ p.1 + 1)
    (hi : Fin ν → Bool) (g : (Fin ν → Bool) → Bool)
    (hbit : IsBitonic01 (2 ^ m) (fun i => g (blockAddr m hi i.1))) :
    IsMono01 (bitonicAsc ν p hi) (2 ^ m)
      (fun i => bitonicRun boolKey (bitonicInner ν p m) g (blockAddr m hi i.1)) := by
  induction m generalizing hi g with
  | zero =>
      intro i j _
      have hij : i = j := Fin.ext (by have := i.2; have := j.2; simp at *)
      subst hij
      cases bitonicAsc ν p hi <;> simp
  | succ m ih =>
      have hm_lt : m < ν := by have := p.2; omega
      have hinner : bitonicInner ν p (m + 1) = (p, ⟨m, hm_lt⟩) :: bitonicInner ν p m := by
        simp [bitonicInner, hm_lt]
      rw [hinner]
      set g1 := bitonicStep boolKey (p, ⟨m, hm_lt⟩) g
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
      let s : Fin (2 ^ m + 2 ^ m) → Bool := fun i => g (blockAddr (m + 1) hi i.1)
      have hsBit : IsBitonic01 (2 ^ m + 2 ^ m) s := by
        rcases hbit with ⟨b, l, r, hlr, hrn, hs⟩
        exact ⟨b, l, r, hlr, by omega, fun i => hs ⟨i.1, by omega⟩⟩
      have ⟨hMinBit, hMaxBit, hConst⟩ := bitonicSplit01 hsBit
      let hiLo := Function.update hi ⟨m, hm_lt⟩ false
      let hiHi := Function.update hi ⟨m, hm_lt⟩ true
      have hascLo : bitonicAsc ν p hiLo = bitonicAsc ν p hi := by
        unfold bitonicAsc hiLo
        split_ifs with h
        · have hne : (⟨p.1 + 1, h⟩ : Fin ν) ≠ ⟨m, hm_lt⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          rw [Function.update_of_ne hne]
        · rfl
      have hascHi : bitonicAsc ν p hiHi = bitonicAsc ν p hi := by
        unfold bitonicAsc hiHi
        split_ifs with h
        · have hne : (⟨p.1 + 1, h⟩ : Fin ν) ≠ ⟨m, hm_lt⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          rw [Function.update_of_ne hne]
        · rfl
      have hg1Lo : ∀ i : Fin (2 ^ m), g1 (blockAddr m hiLo i.1) =
          if bitonicAsc ν p hi then
            (s ⟨i.1, by omega⟩ && s ⟨i.1 + 2 ^ m, by omega⟩)
          else
            (s ⟨i.1, by omega⟩ || s ⟨i.1 + 2 ^ m, by omega⟩) := by
        intro i
        dsimp only [g1, hiLo]
        rw [← blockAddr_split_lo hm_lt hi i.1 i.2, bitonicStep_bool_eq]
        rw [bitonicAsc_blockAddr p hm hi i.1, blockAddr_xor_bitonicMask_top hm_lt hi i.1 i.2,
          blockAddr_bit_lt hi i.1 ⟨m, hm_lt⟩ (Nat.lt_succ_self m), Nat.testBit_lt_two_pow i.2]
        simp only [Bool.false_eq_true, ↓reduceIte, s]
      have hg1Hi : ∀ i : Fin (2 ^ m), g1 (blockAddr m hiHi i.1) =
          if bitonicAsc ν p hi then
            (s ⟨i.1, by omega⟩ || s ⟨i.1 + 2 ^ m, by omega⟩)
          else
            (s ⟨i.1, by omega⟩ && s ⟨i.1 + 2 ^ m, by omega⟩) := by
        intro i
        dsimp only [g1, hiHi]
        rw [← blockAddr_split_hi hm_lt hi i.1 i.2, bitonicStep_bool_eq]
        have hpart : (fun j => xor (blockAddr (m + 1) hi (i.1 + 2 ^ m) j) (bitonicMask ⟨m, hm_lt⟩ j)) =
            blockAddr (m + 1) hi i.1 := by
          rw [← blockAddr_xor_bitonicMask_top hm_lt hi i.1 i.2]
          exact xor_bitonicMask_invol ⟨m, hm_lt⟩ _
        have hbit1 : (i.1 + 2 ^ m).testBit m = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos m),
            Nat.div_eq_of_lt i.2]; simp
        rw [bitonicAsc_blockAddr p hm hi (i.1 + 2 ^ m), hpart,
          blockAddr_bit_lt hi (i.1 + 2 ^ m) ⟨m, hm_lt⟩ (Nat.lt_succ_self m), hbit1]
        simp only [↓reduceIte, s]
      have hBitLo : IsBitonic01 (2 ^ m) (fun i => g1 (blockAddr m hiLo i.1)) := by
        cases hasc : bitonicAsc ν p hi
        · simpa [hg1Lo, hasc] using hMaxBit
        · simpa [hg1Lo, hasc] using hMinBit
      have hBitHi : IsBitonic01 (2 ^ m) (fun i => g1 (blockAddr m hiHi i.1)) := by
        cases hasc : bitonicAsc ν p hi
        · simpa [hg1Hi, hasc] using hMinBit
        · simpa [hg1Hi, hasc] using hMaxBit
      have hMonoLo : IsMono01 (bitonicAsc ν p hi) (2 ^ m)
          (fun i => bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr m hiLo i.1)) := by
        rw [← hascLo]; exact ih (Nat.le_of_succ_le hm) hiLo g1 hBitLo
      have hMonoHi : IsMono01 (bitonicAsc ν p hi) (2 ^ m)
          (fun i => bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr m hiHi i.1)) := by
        rw [← hascHi]; exact ih (Nat.le_of_succ_le hm) hiHi g1 hBitHi
      intro i j hij
      change if bitonicAsc ν p hi = true then
          (bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr (m + 1) hi i.1) = true →
           bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr (m + 1) hi j.1) = true)
        else
          (bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr (m + 1) hi j.1) = true →
           bitonicRun boolKey (bitonicInner ν p m) g1 (blockAddr (m + 1) hi i.1) = true)
      by_cases hi1 : i.1 < 2 ^ m <;> by_cases hj1 : j.1 < 2 ^ m
      · rw [blockAddr_split_lo hm_lt hi i.1 hi1, blockAddr_split_lo hm_lt hi j.1 hj1]
        exact hMonoLo ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ hij
      · rw [blockAddr_split_lo hm_lt hi i.1 hi1]
        have hj' : j.1 - 2 ^ m < 2 ^ m := by have := j.2; omega
        have hjeq : j.1 = (j.1 - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel (Nat.not_lt.mp hj1)).symm
        rw [hjeq, blockAddr_split_hi hm_lt hi (j.1 - 2 ^ m) hj']
        cases hasc : bitonicAsc ν p hi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hhj
          rcases hConst with hMinF | hMaxT
          · have hfalse : bitonicRun boolKey (bitonicInner ν p m) g1
                (blockAddr m hiHi (j.1 - 2 ^ m)) = false :=
              bitonicInner_const p m (Nat.le_of_succ_le hm) hiHi false g1
                (fun r => by rw [hg1Hi r, hasc]; exact hMinF r) ⟨j.1 - 2 ^ m, hj'⟩
            rw [hfalse] at hhj; exact Bool.noConfusion hhj
          · exact bitonicInner_const p m (Nat.le_of_succ_le hm) hiLo true g1
              (fun r => by rw [hg1Lo r, hasc]; exact hMaxT r) ⟨i.1, hi1⟩
        · simp only [↓reduceIte]
          intro hhi
          rcases hConst with hMinF | hMaxT
          · have hfalse : bitonicRun boolKey (bitonicInner ν p m) g1
                (blockAddr m hiLo i.1) = false :=
              bitonicInner_const p m (Nat.le_of_succ_le hm) hiLo false g1
                (fun r => by rw [hg1Lo r, hasc]; exact hMinF r) ⟨i.1, hi1⟩
            rw [hfalse] at hhi; exact Bool.noConfusion hhi
          · exact bitonicInner_const p m (Nat.le_of_succ_le hm) hiHi true g1
              (fun r => by rw [hg1Hi r, hasc]; exact hMaxT r) ⟨j.1 - 2 ^ m, hj'⟩
      · omega
      · have hi' : i.1 - 2 ^ m < 2 ^ m := by have := i.2; omega
        have hj' : j.1 - 2 ^ m < 2 ^ m := by have := j.2; omega
        have hieq : i.1 = (i.1 - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel (Nat.not_lt.mp hi1)).symm
        have hjeq : j.1 = (j.1 - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel (Nat.not_lt.mp hj1)).symm
        rw [hieq, blockAddr_split_hi hm_lt hi (i.1 - 2 ^ m) hi',
          hjeq, blockAddr_split_hi hm_lt hi (j.1 - 2 ^ m) hj']
        exact hMonoHi ⟨i.1 - 2 ^ m, hi'⟩ ⟨j.1 - 2 ^ m, hj'⟩ (by dsimp only; omega)

/-- First `k` outer passes of Batcher's bitonic sort. -/
def bitonicPrefixStages (ν : ℕ) : ℕ → List (Fin ν × Fin ν)
  | 0 => []
  | k + 1 =>
      if h : k < ν then bitonicPrefixStages ν k ++ bitonicInner ν ⟨k, h⟩ (k + 1)
      else bitonicPrefixStages ν k

lemma bitonicPrefixStages_full (ν : ℕ) :
    bitonicPrefixStages ν ν = bitonicStages ν := by
  have haux : ∀ k (hk : k ≤ ν),
      bitonicPrefixStages ν k =
        ((List.finRange k).map (fun i => Fin.castLE hk i)).flatMap
          (fun p => bitonicInner ν p (p.1 + 1)) := by
    intro k hk
    induction k with
    | zero => simp [bitonicPrefixStages]
    | succ k ih =>
        have hklt : k < ν := by omega
        simp only [bitonicPrefixStages, hklt, ↓reduceDIte, List.finRange_succ_last,
          List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton]
        rw [ih (Nat.le_of_succ_le hk)]
        congr 1
        simp [List.map_map, Function.comp_def]
  rw [haux ν le_rfl]
  simp [bitonicStages]

lemma bitonicRun_append {ν : ℕ} {α : Type} (key : α → ℕ)
    (l1 l2 : List (Fin ν × Fin ν)) (f : (Fin ν → Bool) → α) :
    bitonicRun key (l1 ++ l2) f = bitonicRun key l2 (bitonicRun key l1 f) := by
  unfold bitonicRun; rw [List.foldl_append]

lemma bitonicPrefix_mono01 {ν : ℕ} (k : ℕ) (hk : k ≤ ν) (g : (Fin ν → Bool) → Bool)
    (hi : Fin ν → Bool) :
    IsMono01 (if h : k < ν then !(hi ⟨k, h⟩) else true) (2 ^ k)
      (fun i => bitonicRun boolKey (bitonicPrefixStages ν k) g (blockAddr k hi i.1)) := by
  induction k generalizing hi with
  | zero =>
      intro i j _
      have hij : i = j := Fin.ext (by have := i.2; have := j.2; simp at *)
      subst hij
      cases (if h : 0 < ν then !(hi ⟨0, h⟩) else true) <;> simp
  | succ k ih =>
      have hklt : k < ν := by omega
      simp only [bitonicPrefixStages, hklt, ↓reduceDIte]
      rw [bitonicRun_append]
      set gK := bitonicRun boolKey (bitonicPrefixStages ν k) g
      let hiLo := Function.update hi ⟨k, hklt⟩ false
      let hiHi := Function.update hi ⟨k, hklt⟩ true
      have hLo : IsMono01 true (2 ^ k) (fun i => gK (blockAddr k hiLo i.1)) := by
        have h := ih (Nat.le_of_succ_le hk) hiLo
        simpa [hiLo, hklt] using h
      have hHi : IsMono01 false (2 ^ k) (fun i => gK (blockAddr k hiHi i.1)) := by
        have h := ih (Nat.le_of_succ_le hk) hiHi
        simpa [hiHi, hklt] using h
      have hBit : IsBitonic01 (2 ^ (k + 1)) (fun i => gK (blockAddr (k + 1) hi i.1)) := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        have hcat := isMono01_concat_bitonic (m := 2 ^ k)
          (fun i => gK (blockAddr (k + 1) hi i.1))
          (by simpa [blockAddr_split_lo hklt hi _ (Fin.is_lt _)] using hLo)
          (by simpa [blockAddr_split_hi hklt hi _ (Fin.is_lt _)] using hHi)
        rcases hcat with ⟨b, l, r, hlr, hrn, hs⟩
        exact ⟨b, l, r, hlr, by omega, fun i => hs ⟨i.1, by omega⟩⟩
      have hMerged := bitonicMerge01 ⟨k, hklt⟩ (k + 1) le_rfl hi gK hBit
      simpa [bitonicAsc] using hMerged

lemma bitsToNat_blockAddr_full {ν : ℕ} (x : Fin ν → Bool) :
    blockAddr ν (fun _ => false) (bitsToNat x) = x := by
  funext j
  unfold blockAddr
  rw [if_pos j.2]
  induction ν with
  | zero => exact Fin.elim0 j
  | succ ν ih =>
      rw [bitsToNat_succ_eq]
      refine Fin.cases ?_ ?_ j
      · simp [Nat.testBit]; cases x 0 <;> simp
      · intro j'
        simp only [Fin.val_succ, Nat.testBit_succ]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have h0 : (if x 0 = true then 1 else 0) / 2 = 0 := by cases x 0 <;> decide
        rw [h0, zero_add]
        exact ih (fun r => x r.succ) j'

/-- Full correctness of Batcher's bitonic sort: output keys are monotonically non-decreasing in `bitsToNat`. -/
lemma bitonicSort_sorted {ν : ℕ} {α : Type} (key : α → ℕ) (f : (Fin ν → Bool) → α)
    (x y : Fin ν → Bool) (hxy : bitsToNat x ≤ bitsToNat y) :
    key (bitonicSort key f x) ≤ key (bitonicSort key f y) := by
  let T := key (bitonicSort key f x)
  have h01 := bitonicPrefix_mono01 (ν := ν) ν le_rfl (fun z => decide (T ≤ key (f z))) (fun _ => false)
  simp only [lt_self_iff_false, ↓reduceDIte, bitonicPrefixStages_full] at h01
  have htx : bitonicRun boolKey (bitonicStages ν) (fun z => decide (T ≤ key (f z))) x = true := by
    rw [← congrFun (bitonicRun_thresh key T (bitonicStages ν) f) x]
    exact decide_eq_true le_rfl
  have hty : bitonicRun boolKey (bitonicStages ν) (fun z => decide (T ≤ key (f z))) y = true := by
    have hstep := h01 ⟨bitsToNat x, bitsToNat_lt x⟩ ⟨bitsToNat y, bitsToNat_lt y⟩ hxy
    simp only [↓reduceIte, bitsToNat_blockAddr_full] at hstep
    exact hstep htx
  rw [← congrFun (bitonicRun_thresh key T (bitonicStages ν) f) y, decide_eq_true_eq] at hty
  exact hty

/-! ## Section 8: Proof of Part (2) — XOR-Shifted Trace Network -/

/-! ### Section 8A: Memory Access Records & Sorting Consistency Equivalence -/

def natToBits (ν n : ℕ) : Fin ν → Bool := fun j => n.testBit j.1

lemma bitsToNat_natToBits {ν n : ℕ} (hn : n < 2 ^ ν) :
    bitsToNat (natToBits ν n) = n :=
  bitsToNat_of_testBit n hn

lemma natToBits_bitsToNat {ν : ℕ} (x : Fin ν → Bool) :
    natToBits ν (bitsToNat x) = x := by
  funext j; unfold natToBits; rw [bitsToNat_testBit, dif_pos j.2]

lemma bitsToNat_inj {ν : ℕ} {x y : Fin ν → Bool} (h : bitsToNat x = bitsToNat y) : x = y := by
  rw [← natToBits_bitsToNat x, ← natToBits_bitsToNat y, h]

lemma cpuStep_loadMem_props (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (coin : Bool)
    (readVal : BitVec w) :
    ((cpuStep prog s coin readVal).isLoadMem = true ↔
      (cpuStep prog s coin readVal).memAct = true ∧ (cpuStep prog s coin readVal).memWr = false) ∧
    ((cpuStep prog s coin readVal).isLoadMem = true →
      (cpuStep prog s coin readVal).memVal = readVal ∧
      (cpuStep prog s coin readVal).memAddr = cpuValA prog s) := by
  unfold cpuStep cpuValA
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpc : s.pc.1 < prog.length
    · simp only [hpc, ↓reduceDIte]
      generalize prog[s.pc.1]'hpc = instr
      cases instr <;> simp [instrRegA]
    · simp [hpc]
  · simp

/-- Memory access record for offline memory checking via Batcher bitonic sort. -/
structure MemRec (w ν : ℕ) where
  inact : Bool
  addr : BitVec w
  time : Fin ν → Bool
  wr : Bool
  val : BitVec w

/-- Lexicographic sorting key bits (LSB..MSB): `time` (low `ν`), `addr` (mid `w`), `inact` (MSB). -/
def recKeyBits {w ν : ℕ} (r : MemRec w ν) : Fin (ν + w + 1) → Bool :=
  fun k =>
    if h1 : k.1 < ν then r.time ⟨k.1, h1⟩
    else if _h2 : k.1 < ν + w then r.addr.getLsbD (k.1 - ν)
    else r.inact

def recKey {w ν : ℕ} (r : MemRec w ν) : ℕ := bitsToNat (recKeyBits r)

lemma recKey_eq {w ν : ℕ} (r : MemRec w ν) :
    recKey r = bitsToNat r.time + 2 ^ ν * r.addr.toNat +
      (if r.inact then 2 ^ (ν + w) else 0) := by
  unfold recKey bitsToNat
  rw [Fin.sum_univ_castSucc]
  have hlast : (if recKeyBits r (Fin.last (ν + w)) = true then 2 ^ (Fin.last (ν + w)).1 else 0) =
      if r.inact then 2 ^ (ν + w) else 0 := by
    simp [recKeyBits]
  rw [hlast]
  congr 1
  -- Split `Fin (ν + w)` into `Fin ν` and `Fin w`
  have hsplit : (∑ i : Fin (ν + w), if recKeyBits r i.castSucc = true then 2 ^ i.1 else 0) =
      (∑ i : Fin ν, if r.time i = true then 2 ^ i.1 else 0) +
      (∑ j : Fin w, if r.addr.getLsbD j.1 = true then 2 ^ (ν + j.1) else 0) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [recKeyBits, i.2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ (ν + j.1 < ν) := by omega
      have h2 : ν + j.1 < ν + w := by have := j.2; omega
      simp [recKeyBits, h1, h2]
  simp only [Fin.val_castSucc]
  rw [hsplit]
  congr 1
  rw [← bitsToNat_bitVec_getLsbD r.addr]
  unfold bitsToNat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : r.addr.getLsbD j.1 = true <;> simp [h, pow_add]

lemma recKey_le_components {w ν : ℕ} {r₁ r₂ : MemRec w ν}
    (h1 : r₁.inact = false) (h2 : r₂.inact = false) :
    recKey r₁ ≤ recKey r₂ ↔
      r₁.addr.toNat < r₂.addr.toNat ∨
      (r₁.addr.toNat = r₂.addr.toNat ∧ bitsToNat r₁.time ≤ bitsToNat r₂.time) := by
  rw [recKey_eq, recKey_eq, h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have ht1 := bitsToNat_lt r₁.time
  have ht2 := bitsToNat_lt r₂.time
  constructor
  · intro hle
    by_cases hlt : r₁.addr.toNat < r₂.addr.toNat
    · exact Or.inl hlt
    · by_cases heq : r₁.addr.toNat = r₂.addr.toNat
      · rw [heq] at hle; exact Or.inr ⟨heq, by omega⟩
      · exfalso
        have hgt : r₂.addr.toNat + 1 ≤ r₁.addr.toNat := by omega
        have hmul : 2 ^ ν * (r₂.addr.toNat + 1) ≤ 2 ^ ν * r₁.addr.toNat :=
          Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_succ] at hmul
        omega
  · rintro (hlt | ⟨heq, htle⟩)
    · have hmul : 2 ^ ν * (r₁.addr.toNat + 1) ≤ 2 ^ ν * r₂.addr.toNat :=
        Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at hmul
      omega
    · rw [heq]; omega

lemma recKey_lt_of_addr_eq {w ν : ℕ} {r₁ r₂ : MemRec w ν}
    (h1 : r₁.inact = false) (h2 : r₂.inact = false)
    (ha : r₁.addr = r₂.addr) (ht : bitsToNat r₁.time < bitsToNat r₂.time) :
    recKey r₁ < recKey r₂ := by
  rw [recKey_eq, recKey_eq, h1, h2, ha]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  omega

lemma recKey_sandwich {w ν : ℕ} {r₁ r₂ r₃ : MemRec w ν}
    (h1 : r₁.inact = false) (h3 : r₃.inact = false)
    (ha : r₁.addr = r₃.addr)
    (h12 : recKey r₁ ≤ recKey r₂) (h23 : recKey r₂ ≤ recKey r₃) :
    r₂.inact = false ∧ r₂.addr = r₁.addr ∧
      bitsToNat r₁.time ≤ bitsToNat r₂.time ∧ bitsToNat r₂.time ≤ bitsToNat r₃.time := by
  have h2inact : r₂.inact = false := by
    cases hin : r₂.inact
    · rfl
    · exfalso
      rw [recKey_eq, recKey_eq, hin, h3] at h23
      simp only [↓reduceIte, Bool.false_eq_true, add_zero] at h23
      have ht3 := bitsToNat_lt r₃.time
      have ha3 : r₃.addr.toNat + 1 ≤ 2 ^ w := r₃.addr.isLt
      have hmul : 2 ^ ν * (r₃.addr.toNat + 1) ≤ 2 ^ ν * 2 ^ w := Nat.mul_le_mul_left _ ha3
      rw [Nat.mul_succ, ← pow_add] at hmul
      omega
  have hle1 := (recKey_le_components h1 h2inact).mp h12
  have hle2 := (recKey_le_components h2inact h3).mp h23
  have haeq : r₂.addr.toNat = r₁.addr.toNat := by
    rcases hle1 with hA | ⟨hA, _⟩ <;> rcases hle2 with hB | ⟨hB, _⟩ <;>
      have := congrArg BitVec.toNat ha <;> omega
  have ha2 : r₂.addr = r₁.addr := BitVec.eq_of_toNat_eq haeq
  rw [recKey_eq, recKey_eq, h1, h2inact, ha2] at h12
  rw [recKey_eq, recKey_eq, h2inact, h3, ha2, ha] at h23
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h12 h23
  exact ⟨h2inact, ha2, by omega, by omega⟩

/-- Local adjacent-row memory consistency predicate on the sorted record array. -/
def memPairOk {w ν : ℕ} (hasPrev : Bool) (prev curr : MemRec w ν) : Bool :=
  if curr.inact || curr.wr then true
  else if hasPrev && !prev.inact && decide (prev.addr = curr.addr) then
    decide (curr.val = prev.val)
  else
    decide (curr.val = 0)

/-- Initial record at integer row index `idx` before Batcher sorting. -/
def traceRec0At {w ν T : ℕ} (R : ℕ) (D : ℕ → BitVec w)
    (stepAct : Fin T → Bool) (stepWr : Fin T → Bool)
    (stepAddr stepVal : Fin T → BitVec w)
    (idx : ℕ) : MemRec w ν :=
  if _hR : idx < R then
    { inact := false, addr := BitVec.ofNat w idx, time := fun _ => false,
      wr := true, val := D idx }
  else if h : idx < R + T then
    let t : Fin T := ⟨idx - R, by omega⟩
    if stepAct t then
      { inact := false, addr := stepAddr t, time := natToBits ν (t.1 + 1),
        wr := stepWr t, val := stepVal t }
    else
      { inact := true, addr := 0, time := fun _ => false, wr := false, val := 0 }
  else
    { inact := true, addr := 0, time := fun _ => false, wr := false, val := 0 }

/-- Initial record array before Batcher sorting for a CPU trajectory `(stepRes)` and tape `D`. -/
def traceRec0 {w ν T : ℕ} (R : ℕ) (D : ℕ → BitVec w)
    (stepAct : Fin T → Bool) (stepWr : Fin T → Bool)
    (stepAddr stepVal : Fin T → BitVec w)
    (x : Fin ν → Bool) : MemRec w ν :=
  traceRec0At R D stepAct stepWr stepAddr stepVal (bitsToNat x)

lemma traceRec0_active_key_inj {w ν T R : ℕ} (hRw : R ≤ 2 ^ w) (hTν : T < 2 ^ ν)
    (D : ℕ → BitVec w) (stepAct stepWr : Fin T → Bool) (stepAddr stepVal : Fin T → BitVec w)
    {x₁ x₂ : Fin ν → Bool}
    (ha1 : (traceRec0 R D stepAct stepWr stepAddr stepVal x₁).inact = false)
    (ha2 : (traceRec0 R D stepAct stepWr stepAddr stepVal x₂).inact = false)
    (hkey : recKey (traceRec0 R D stepAct stepWr stepAddr stepVal x₁) =
            recKey (traceRec0 R D stepAct stepWr stepAddr stepVal x₂)) :
    x₁ = x₂ := by
  have h12 := (recKey_le_components ha1 ha2).mp (le_of_eq hkey)
  have h21 := (recKey_le_components ha2 ha1).mp (le_of_eq hkey.symm)
  have haddr : (traceRec0 R D stepAct stepWr stepAddr stepVal x₁).addr.toNat =
               (traceRec0 R D stepAct stepWr stepAddr stepVal x₂).addr.toNat := by
    rcases h12 with h | ⟨h, _⟩ <;> rcases h21 with h' | ⟨h', _⟩ <;> omega
  have htime : bitsToNat (traceRec0 R D stepAct stepWr stepAddr stepVal x₁).time =
               bitsToNat (traceRec0 R D stepAct stepWr stepAddr stepVal x₂).time := by
    rcases h12 with h | ⟨_, h⟩ <;> rcases h21 with h' | ⟨_, h'⟩ <;> omega
  have hzero : bitsToNat (fun _ : Fin ν => false) = 0 := by simp [bitsToNat]
  unfold traceRec0 traceRec0At at ha1 ha2 haddr htime
  dsimp only at ha1 ha2 haddr htime
  by_cases hx1 : bitsToNat x₁ < R <;> by_cases hx2 : bitsToNat x₂ < R
  · simp only [hx1, hx2, ↓reduceDIte, BitVec.toNat_ofNat] at haddr
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at haddr
    exact bitsToNat_inj haddr
  · simp only [hx1, hx2, ↓reduceDIte] at ha2 htime
    split_ifs at ha2 htime with h2 hact2
    · rw [hzero, bitsToNat_natToBits (by omega)] at htime
      omega
  · simp only [hx1, hx2, ↓reduceDIte] at ha1 htime
    split_ifs at ha1 htime with h1 hact1
    · rw [hzero, bitsToNat_natToBits (by omega)] at htime
      omega
  · simp only [hx1, hx2, ↓reduceDIte] at ha1 ha2 htime
    split_ifs at ha1 ha2 htime with h1 hact1 h2 hact2
    · rw [bitsToNat_natToBits (by omega), bitsToNat_natToBits (by omega)] at htime
      exact bitsToNat_inj (by omega)

/-- Sequential memory state `M_t` produced by applying writes `0 .. t - 1` to `D`. -/
def seqMem {w T : ℕ} (D : ℕ → BitVec w) (stepAct stepWr : Fin T → Bool)
    (stepAddr stepVal : Fin T → BitVec w) : (t : ℕ) → t ≤ T → ℕ → BitVec w
  | 0, _ => D
  | t + 1, ht =>
      let prev := seqMem D stepAct stepWr stepAddr stepVal t (Nat.le_of_succ_le ht)
      let idx : Fin T := ⟨t, ht⟩
      if stepAct idx && stepWr idx then
        Function.update prev (stepAddr idx).toNat (stepVal idx)
      else prev

lemma seqMem_unchanged {w T : ℕ} (D : ℕ → BitVec w) (stepAct stepWr : Fin T → Bool)
    (stepAddr stepVal : Fin T → BitVec w) (a : BitVec w)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ T)
    (hno : ∀ s : Fin T, t₁ ≤ s.1 → s.1 < t₂ → stepAct s = true → stepAddr s ≠ a) :
    seqMem D stepAct stepWr stepAddr stepVal t₂ h2 a.toNat =
    seqMem D stepAct stepWr stepAddr stepVal t₁ (le_trans h12 h2) a.toNat := by
  induction t₂ with
  | zero =>
      have : t₁ = 0 := by omega
      subst this; rfl
  | succ k ih =>
      by_cases hlt : t₁ ≤ k
      · conv_lhs => unfold seqMem
        dsimp only
        have hstep :
            (if stepAct ⟨k, h2⟩ && stepWr ⟨k, h2⟩ then
              Function.update (seqMem D stepAct stepWr stepAddr stepVal k (Nat.le_of_succ_le h2))
                (stepAddr ⟨k, h2⟩).toNat (stepVal ⟨k, h2⟩)
            else seqMem D stepAct stepWr stepAddr stepVal k (Nat.le_of_succ_le h2)) a.toNat =
            seqMem D stepAct stepWr stepAddr stepVal k (Nat.le_of_succ_le h2) a.toNat := by
          split_ifs with h
          · rw [Bool.and_eq_true] at h
            have hne := hno ⟨k, h2⟩ hlt (Nat.lt_succ_self k) h.1
            exact Function.update_of_ne (fun heq => hne (BitVec.eq_of_toNat_eq heq.symm)) _ _
          · rfl
        rw [hstep]
        exact ih hlt (Nat.le_of_succ_le h2) (fun s hs1 hs2 ha => hno s hs1 (Nat.lt_succ_of_lt hs2) ha)
      · have heq : t₁ = k + 1 := by omega
        subst heq; rfl

/-- Core Equivalence: for ANY sorted permutation `sorted = rec0 ∘ π`, the local adjacent-row
memory check holds on all `2^ν` rows IF AND ONLY IF every read (`stepAct t = true ∧ stepWr t = false`)
returns `seqMem ... t (stepAddr t).toNat`! -/
theorem sortedMemCheck_iff_seqMem {w ν T R : ℕ}
    (hRw : R ≤ 2 ^ w) (hRTν : R + T ≤ 2 ^ ν) (hTν : T < 2 ^ ν)
    (D : ℕ → BitVec w) (hDsupp : ∀ a, R ≤ a → D a = 0)
    (stepAct stepWr : Fin T → Bool) (stepAddr stepVal : Fin T → BitVec w)
    (π : (Fin ν → Bool) ≃ (Fin ν → Bool))
    (hsort : ∀ x y : Fin ν → Bool, bitsToNat x ≤ bitsToNat y →
      recKey (traceRec0 R D stepAct stepWr stepAddr stepVal (π x)) ≤
      recKey (traceRec0 R D stepAct stepWr stepAddr stepVal (π y))) :
    let rec0 := traceRec0 R D stepAct stepWr stepAddr stepVal
    let sorted := fun x => rec0 (π x)
    (∀ x : Fin ν → Bool,
      match lowestOne x with
      | none => memPairOk false (sorted x) (sorted x) = true
      | some k => memPairOk true (sorted (fun j => xor (x j) (carryMask k j))) (sorted x) = true) ↔
    (∀ t : Fin T, stepAct t = true → stepWr t = false →
      stepVal t = seqMem D stepAct stepWr stepAddr stepVal t.1 (le_of_lt t.2) (stepAddr t).toNat) := by
  intro rec0 sorted
  -- Helper: evaluate `memPairOk` at a row `x`
  let rowOk (x : Fin ν → Bool) : Prop :=
    match lowestOne x with
    | none => memPairOk false (sorted x) (sorted x) = true
    | some k => memPairOk true (sorted (fun j => xor (x j) (carryMask k j))) (sorted x) = true
  have hzero_time : bitsToNat (fun _ : Fin ν => false) = 0 := by simp [bitsToNat]
  -- Helper: key-based identification of the immediate predecessor of step `t`'s sorted row
  have hstep_equiv : ∀ (t : Fin T) (hact : stepAct t = true) (hwr : stepWr t = false),
      (∀ s : Fin T, s.1 < t.1 → stepAct s = true → stepWr s = false →
        stepVal s = seqMem D stepAct stepWr stepAddr stepVal s.1 (le_of_lt s.2) (stepAddr s).toNat) →
      (rowOk (π.symm (natToBits ν (R + t.1))) ↔
        stepVal t = seqMem D stepAct stepWr stepAddr stepVal t.1 (le_of_lt t.2) (stepAddr t).toNat) := by
    intro t hact hwr hprevReads
    set x := π.symm (natToBits ν (R + t.1))
    set a := stepAddr t
    have hrec_x : sorted x =
        { inact := false, addr := a, time := natToBits ν (t.1 + 1), wr := false, val := stepVal t } := by
      dsimp only [sorted, x, rec0, traceRec0]
      rw [Equiv.apply_symm_apply, bitsToNat_natToBits (by omega)]
      unfold traceRec0At
      have h1 : ¬ (R + t.1 < R) := by omega
      have h2 : R + t.1 < R + T := by omega
      have hsub : (⟨R + t.1 - R, by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
      simp only [h1, ↓reduceDIte, h2, hact, hwr, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl
    have hx_time : bitsToNat (sorted x).time = t.1 + 1 := by
      rw [hrec_x]; exact bitsToNat_of_testBit _ (by omega)
    -- Helper: what does an active record `rec0 z` with `addr = a` and `time < t + 1` look like?
    let earlierPred (z : Fin ν → Bool) : Prop :=
      (rec0 z).inact = false ∧ (rec0 z).addr = a ∧ bitsToNat (rec0 z).time < t.1 + 1
    -- Any earlier active record `z` with `addr = a` has value equal to `seqMem` at its timestamp!
    have hearlier_val : ∀ z, earlierPred z →
        (bitsToNat z < R ∧ bitsToNat (rec0 z).time = 0 ∧ (rec0 z).val = D a.toNat) ∨
        (∃ s : Fin T, bitsToNat z = R + s.1 ∧ s.1 < t.1 ∧ stepAct s = true ∧ stepAddr s = a ∧
          bitsToNat (rec0 z).time = s.1 + 1 ∧
          (rec0 z).val = seqMem D stepAct stepWr stepAddr stepVal (s.1 + 1) s.2 a.toNat) := by
      intro z ⟨hz_act, hz_addr, hz_time⟩
      unfold rec0 traceRec0 traceRec0At at hz_act hz_addr hz_time ⊢
      dsimp only at hz_act hz_addr hz_time ⊢
      by_cases hzR : bitsToNat z < R
      · left
        simp only [hzR, ↓reduceDIte] at hz_addr
        have haddr_eq : a.toNat = bitsToNat z := by
          have := congrArg BitVec.toNat hz_addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          exact this.symm
        exact ⟨hzR, by simp [hzR, hzero_time], by simp [hzR, haddr_eq]⟩
      · right
        simp only [hzR, ↓reduceDIte] at hz_act hz_addr hz_time
        split_ifs at hz_act hz_addr hz_time with hzRT hact_s
        · let s : Fin T := ⟨bitsToNat z - R, by omega⟩
          have hs_addr : stepAddr s = a := hz_addr
          have hs_time : bitsToNat (natToBits ν (s.1 + 1)) = s.1 + 1 :=
            bitsToNat_natToBits (by omega)
          rw [hs_time] at hz_time
          refine ⟨s, by dsimp [s]; omega, by omega, hact_s, hs_addr, ?_, ?_⟩
          · simp only [hzR, ↓reduceDIte, hzRT, hact_s, ↓reduceIte]; exact hs_time
          · simp only [hzR, ↓reduceDIte, hzRT, hact_s, ↓reduceIte]
            conv_rhs => unfold seqMem
            dsimp only
            have hs_eq : (⟨s.1, s.2⟩ : Fin T) = s := rfl
            rw [hs_eq]
            cases hwr_s : stepWr s
            · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have hprev := hprevReads s (by omega) hact_s hwr_s
              rw [hs_addr] at hprev
              exact hprev
            · have hs_act : stepAct s = true := hact_s
              simp [hs_act, hs_addr]
    -- Case split: is there ANY earlier active record for address `a`?
    by_cases hex : ∃ z : Fin ν → Bool, earlierPred z
    · -- There IS an earlier active record for `a`. Pick the one with MAXIMAL timestamp!
      classical
      have hne_fin : (Finset.univ.filter (fun z : Fin ν → Bool => earlierPred z)).Nonempty := by
        rcases hex with ⟨z, hz⟩; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      obtain ⟨zMax, hzMax_mem, hzMax_max⟩ :=
        Finset.exists_max_image (Finset.univ.filter (fun z : Fin ν → Bool => earlierPred z))
          (fun z => bitsToNat (rec0 z).time) hne_fin
      have hzMax : earlierPred zMax := (Finset.mem_filter.mp hzMax_mem).2
      set yMax := π.symm zMax
      have hyMax_sorted : sorted yMax = rec0 zMax := by dsimp [sorted, yMax]; rw [Equiv.apply_symm_apply]
      have hkey_lt : recKey (sorted yMax) < recKey (sorted x) := by
        rw [hyMax_sorted]
        exact recKey_lt_of_addr_eq hzMax.1 (by rw [hrec_x]) (by rw [hrec_x]; exact hzMax.2.1)
          (by rw [hx_time]; exact hzMax.2.2)
      have hyx_lt : bitsToNat yMax < bitsToNat x := by
        by_contra hge
        have hle : recKey (sorted x) ≤ recKey (sorted yMax) := hsort x yMax (Nat.not_lt.mp hge)
        omega
      -- So `bitsToNat x > 0`, hence `lowestOne x = some k` and `xPrev = x ⊕ carryMask k`
      have hlow : ∃ k : Fin ν, lowestOne x = some k := by
        cases hl : lowestOne x with
        | none =>
            have h0 := (lowestOne_eq_none_iff x).mp hl
            omega
        | some k => exact ⟨k, rfl⟩
      rcases hlow with ⟨k, hk⟩
      set xPrev : Fin ν → Bool := fun j => xor (x j) (carryMask k j)
      have hxPrev_val : bitsToNat xPrev + 1 = bitsToNat x := lowestOne_carry_add_one x k hk
      -- Prove `xPrev = yMax`!
      have hxPrev_eq : xPrev = yMax := by
        apply bitsToNat_inj
        by_contra hne
        have hy_lt_prev : bitsToNat yMax < bitsToNat xPrev := by omega
        have h12 : recKey (sorted yMax) ≤ recKey (sorted xPrev) := hsort yMax xPrev (le_of_lt hy_lt_prev)
        have h23 : recKey (sorted xPrev) ≤ recKey (sorted x) := hsort xPrev x (by omega)
        have hsand := recKey_sandwich (by rw [hyMax_sorted]; exact hzMax.1) (by rw [hrec_x])
          (by rw [hyMax_sorted, hrec_x]; exact hzMax.2.1) h12 h23
        have hne_px : π xPrev ≠ π x := fun h => by
          have hxpeq : xPrev = x := π.injective h
          rw [hxpeq] at hxPrev_val; omega
        have hkey_ne : recKey (sorted xPrev) ≠ recKey (sorted x) := fun heq =>
          hne_px (traceRec0_active_key_inj hRw hTν D stepAct stepWr stepAddr stepVal
            hsand.1 (show (sorted x).inact = false by rw [hrec_x]) heq)
        have htime_lt : bitsToNat (sorted xPrev).time < t.1 + 1 := by
          have hkey_lt' : recKey (sorted xPrev) < recKey (sorted x) := by omega
          rw [recKey_eq, recKey_eq, hsand.1, hsand.2.1, hyMax_sorted, hzMax.2.1] at hkey_lt'
          rw [hrec_x] at hkey_lt'
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hkey_lt'
          have : bitsToNat (natToBits ν (t.1 + 1)) = t.1 + 1 := bitsToNat_natToBits (by omega)
          omega
        have hprev_earl : earlierPred (π xPrev) :=
          ⟨hsand.1, by rw [hsand.2.1, hyMax_sorted]; exact hzMax.2.1, htime_lt⟩
        have hmax_le := hzMax_max (π xPrev) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_earl⟩)
        have htime_eq : bitsToNat (sorted xPrev).time = bitsToNat (sorted yMax).time := by
          have := hsand.2.2.1; exact le_antisymm (by simpa [hyMax_sorted] using hmax_le) this
        have hkey_eq_y : recKey (sorted xPrev) = recKey (sorted yMax) := by
          rw [recKey_eq, recKey_eq, hsand.1, show (sorted yMax).inact = false from by rw [hyMax_sorted]; exact hzMax.1,
            hsand.2.1, htime_eq]
        have heq_py : π xPrev = π yMax :=
          traceRec0_active_key_inj hRw hTν D stepAct stepWr stepAddr stepVal
            hsand.1 (show (sorted yMax).inact = false by rw [hyMax_sorted]; exact hzMax.1) hkey_eq_y
        have hxpeq : xPrev = yMax := π.injective heq_py
        rw [hxpeq] at hy_lt_prev; omega
      -- Now evaluate `rowOk x` using `xPrev = yMax`
      have hrowOk_iff : rowOk x ↔ stepVal t = (rec0 zMax).val := by
        dsimp only [rowOk]
        rw [hk]
        change memPairOk true (sorted xPrev) (sorted x) = true ↔ _
        rw [hxPrev_eq, hyMax_sorted]
        unfold memPairOk
        rw [hrec_x]
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hzMax.1, Bool.not_false,
          Bool.true_and, hzMax.2.1, decide_true, decide_eq_true_eq]
      rw [hrowOk_iff]
      -- Finally show `(rec0 zMax).val = seqMem ... t a.toNat`!
      have hval_eq : (rec0 zMax).val =
          seqMem D stepAct stepWr stepAddr stepVal t.1 (le_of_lt t.2) a.toNat := by
        rcases hearlier_val zMax hzMax with ⟨hzR, hz0, hzVal⟩ | ⟨s, _, hslt, _, _, hstime, hsVal⟩
        · rw [hzVal]
          symm
          exact seqMem_unchanged D stepAct stepWr stepAddr stepVal a (Nat.zero_le t.1) (le_of_lt t.2)
            (fun u _ hult huAct huAddr => by
              let zu := natToBits ν (R + u.1)
              have hzu_earl : earlierPred zu := by
                dsimp only [earlierPred, rec0, traceRec0, zu]
                rw [bitsToNat_natToBits (by omega)]
                unfold traceRec0At
                have h1 : ¬ (R + u.1 < R) := by omega
                have h2 : R + u.1 < R + T := by omega
                simp only [h1, ↓reduceDIte, h2, huAct, huAddr, ↓reduceIte, Nat.add_sub_cancel_left]
                refine ⟨trivial, trivial, ?_⟩
                rw [bitsToNat_natToBits (by omega)]; omega
              have hle := hzMax_max zu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu_earl⟩)
              have hzu_t : bitsToNat (rec0 zu).time = u.1 + 1 := by
                dsimp only [rec0, traceRec0, zu]
                rw [bitsToNat_natToBits (by omega)]
                unfold traceRec0At
                have h1 : ¬ (R + u.1 < R) := by omega
                have h2 : R + u.1 < R + T := by omega
                simp only [h1, ↓reduceDIte, h2, huAct, ↓reduceIte, Nat.add_sub_cancel_left]
                exact bitsToNat_natToBits (by omega)
              omega)
        · rw [hsVal]
          symm
          exact seqMem_unchanged D stepAct stepWr stepAddr stepVal a (Nat.succ_le_of_lt hslt) (le_of_lt t.2)
            (fun u hu1 hult huAct huAddr => by
              let zu := natToBits ν (R + u.1)
              have hzu_earl : earlierPred zu := by
                dsimp only [earlierPred, rec0, traceRec0, zu]
                rw [bitsToNat_natToBits (by omega)]
                unfold traceRec0At
                have h1 : ¬ (R + u.1 < R) := by omega
                have h2 : R + u.1 < R + T := by omega
                simp only [h1, ↓reduceDIte, h2, huAct, huAddr, ↓reduceIte, Nat.add_sub_cancel_left]
                refine ⟨trivial, trivial, ?_⟩
                rw [bitsToNat_natToBits (by omega)]; omega
              have hle := hzMax_max zu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu_earl⟩)
              have hzu_t : bitsToNat (rec0 zu).time = u.1 + 1 := by
                dsimp only [rec0, traceRec0, zu]
                rw [bitsToNat_natToBits (by omega)]
                unfold traceRec0At
                have h1 : ¬ (R + u.1 < R) := by omega
                have h2 : R + u.1 < R + T := by omega
                simp only [h1, ↓reduceDIte, h2, huAct, ↓reduceIte, Nat.add_sub_cancel_left]
                exact bitsToNat_natToBits (by omega)
              omega)
      rw [hval_eq]
    · -- There is NO earlier active record for address `a`!
      have ha_ge_R : R ≤ a.toNat := by
        by_contra hlt
        apply hex
        refine ⟨natToBits ν a.toNat, ?_⟩
        dsimp only [earlierPred, rec0, traceRec0]
        rw [bitsToNat_natToBits (by omega)]
        unfold traceRec0At
        simp only [Nat.not_le.mp hlt, ↓reduceDIte, true_and, hzero_time, Nat.zero_lt_succ, and_true]
        exact BitVec.eq_of_toNat_eq (by simp)
      have hseq_zero : seqMem D stepAct stepWr stepAddr stepVal t.1 (le_of_lt t.2) a.toNat = 0 := by
        rw [seqMem_unchanged D stepAct stepWr stepAddr stepVal a (Nat.zero_le t.1) (le_of_lt t.2)
          (fun u _ hult huAct huAddr => by
            apply hex
            refine ⟨natToBits ν (R + u.1), ?_⟩
            dsimp only [earlierPred, rec0, traceRec0]
            rw [bitsToNat_natToBits (by omega)]
            unfold traceRec0At
            have h1 : ¬ (R + u.1 < R) := by omega
            have h2 : R + u.1 < R + T := by omega
            simp only [h1, ↓reduceDIte, h2, huAct, huAddr, ↓reduceIte, Nat.add_sub_cancel_left]
            refine ⟨trivial, trivial, ?_⟩
            rw [bitsToNat_natToBits (by omega)]; omega)]
        exact hDsupp a.toNat ha_ge_R
      rw [hseq_zero]
      dsimp only [rowOk]
      cases hl : lowestOne x with
      | none =>
          unfold memPairOk; rw [hrec_x]; simp
      | some k =>
          set xPrev : Fin ν → Bool := fun j => xor (x j) (carryMask k j)
          have hxPrev_val : bitsToNat xPrev + 1 = bitsToNat x := lowestOne_carry_add_one x k hl
          have hnot_same : ((!((sorted xPrev).inact)) && decide ((sorted xPrev).addr = a)) = false := by
            cases hpi : (sorted xPrev).inact
            · simp only [Bool.not_false, Bool.true_and]
              rw [decide_eq_false_iff_not]
              intro hpa
              apply hex
              refine ⟨π xPrev, hpi, hpa, ?_⟩
              have hle : recKey (sorted xPrev) ≤ recKey (sorted x) := hsort xPrev x (by omega)
              have hne_px : π xPrev ≠ π x := fun h => by
                have hxpeq : xPrev = x := π.injective h
                rw [hxpeq] at hxPrev_val; omega
              have hkey_ne : recKey (sorted xPrev) ≠ recKey (sorted x) := fun heq =>
                hne_px (traceRec0_active_key_inj hRw hTν D stepAct stepWr stepAddr stepVal
                  hpi (show (sorted x).inact = false by rw [hrec_x]) heq)
              have hkey_lt : recKey (sorted xPrev) < recKey (sorted x) := by omega
              rw [recKey_eq, recKey_eq, hpi, hpa, hrec_x] at hkey_lt
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hkey_lt
              have : bitsToNat (natToBits ν (t.1 + 1)) = t.1 + 1 := bitsToNat_natToBits (by omega)
              change bitsToNat (sorted xPrev).time < t.1 + 1
              omega
            · rfl
          unfold memPairOk
          rw [hrec_x]
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          change (if ((!((sorted xPrev).inact)) && decide ((sorted xPrev).addr = a)) = true then
              decide (stepVal t = (sorted xPrev).val) else decide (stepVal t = 0)) = true ↔ _
          rw [hnot_same]
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  -- Now prove both directions of the iff!
  constructor
  · intro hall
    -- Strong induction on `t.1`
    have hind : ∀ n (hn : n < T), stepAct ⟨n, hn⟩ = true → stepWr ⟨n, hn⟩ = false →
        stepVal ⟨n, hn⟩ = seqMem D stepAct stepWr stepAddr stepVal n (le_of_lt hn) (stepAddr ⟨n, hn⟩).toNat := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
          intro hn hact hwr
          exact (hstep_equiv ⟨n, hn⟩ hact hwr (fun s hs => ih s.1 hs s.2)).mp (hall _)
    intro t; exact hind t.1 t.2
  · intro hall x
    by_cases hread : (sorted x).inact = false ∧ (sorted x).wr = false
    · -- `π x` must be a step row `R + t` with `stepAct t = true ∧ stepWr t = false`!
      set z := π x
      have hz_act : (rec0 z).inact = false := hread.1
      have hz_wr : (rec0 z).wr = false := hread.2
      have hz_step : ∃ t : Fin T, z = natToBits ν (R + t.1) ∧ stepAct t = true ∧ stepWr t = false := by
        unfold rec0 traceRec0 traceRec0At at hz_act hz_wr
        dsimp only at hz_act hz_wr
        by_cases hzR : bitsToNat z < R
        · simp [hzR] at hz_wr
        · simp only [hzR, ↓reduceDIte] at hz_act hz_wr
          split_ifs at hz_act hz_wr with hzRT hact_t
          · refine ⟨⟨bitsToNat z - R, by omega⟩, ?_, hact_t, hz_wr⟩
            apply bitsToNat_inj
            rw [bitsToNat_natToBits (by omega)]
            dsimp only; omega
      rcases hz_step with ⟨t, hzt, hact, hwr⟩
      have hx_eq : x = π.symm (natToBits ν (R + t.1)) := by
        rw [← hzt]; exact (Equiv.symm_apply_apply π x).symm
      rw [hx_eq]
      exact (hstep_equiv t hact hwr (fun s _ => hall s)).mpr (hall t hact hwr)
    · -- Either `inact = true` or `wr = true`, so `memPairOk = true` immediately!
      have hor : (sorted x).inact = true ∨ (sorted x).wr = true := by
        cases h1 : (sorted x).inact <;> cases h2 : (sorted x).wr <;> simp_all
      cases lowestOne x <;> rcases hor with h | h <;> simp [memPairOk, h]

/-! ### Section 8B: Typed `MaskedSys` Wrapper & Standalone Step/Batcher/Check Circuits -/

/-- Shifted trivalent factor system indexed by arbitrary `Fintype` variable & factor types. -/
structure MaskedSys (mu : ℕ) (V F : Type) [Fintype V] [Fintype F] where
  hF : Nonempty F
  deg : F → ℕ
  deg_le : ∀ f : F, deg f ≤ 3
  portVar : ∀ f : F, Fin (deg f) → V
  portShift : ∀ f : F, Fin (deg f) → (Fin mu → Bool)

/-- Scalar evaluation of a typed `MaskedSys`. -/
def MaskedSys.eval {mu : ℕ} {V F : Type} [Fintype V] [Fintype F]
    (S : MaskedSys mu V F) {K : Type} [Field K]
    (tab : ∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K) : K :=
  ∑ y : V → (Fin mu → Bool) → Bool,
    ∏ f : F, ∏ x : Fin mu → Bool,
      tab f x (fun p => y (S.portVar f p) (fun k => xor (x k) (S.portShift f p k)))

/-- Compile a typed `MaskedSys` into a `MaskedFactorHost` preserving size, shifts, `{0,1}`, locality, and value. -/
lemma MaskedSys.toHost {mu : ℕ} {V F : Type} [Fintype V] [Fintype F]
    (S : MaskedSys mu V F) :
    ∃ (H : MaskedFactorHost mu)
      (facOf : Fin H.nFac → F)
      (tabLift : ∀ {K : Type} [Field K],
        (∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K) →
        ∀ f : Fin H.nFac, (Fin mu → Bool) → (Fin (H.deg f) → Bool) → K),
      H.nVar = Fintype.card V ∧
      H.nFac = Fintype.card F ∧
      (∀ f p, ∃ (f₀ : F) (p₀ : Fin (S.deg f₀)), H.portShift f p = S.portShift f₀ p₀) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K),
        (∀ f x a, tab f x a = 0 ∨ tab f x a = 1) →
        ∀ f x a, tabLift tab f x a = 0 ∨ tabLift tab f x a = 1) ∧
      (∀ {K : Type} [Field K]
        (tab₁ tab₂ : ∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K) (x : Fin mu → Bool),
        (∀ f, tab₁ f x = tab₂ f x) →
        ∀ f, tabLift tab₁ f x = tabLift tab₂ f x) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K)
        (f : Fin H.nFac) (x : Fin mu → Bool) (a : Fin 3 → Bool),
        tabLift tab f x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 (H.deg_le f)⟩) =
          tab (facOf f) x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 (S.deg_le (facOf f))⟩)) ∧
      (∀ {K : Type} [Field K]
        (tab : ∀ f : F, (Fin mu → Bool) → (Fin (S.deg f) → Bool) → K),
        H.eval (tabLift tab) = S.eval tab) := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let H : MaskedFactorHost mu :=
    { nVar := Fintype.card V
      nFac := Fintype.card F
      hnFac := Fintype.card_pos_iff.mpr S.hF
      deg := fun f => S.deg (eF.symm f)
      deg_le := fun f => S.deg_le (eF.symm f)
      portVar := fun f p => eV (S.portVar (eF.symm f) p)
      portShift := fun f p => S.portShift (eF.symm f) p }
  refine ⟨H, fun f => eF.symm f, fun {K} _ tab f x a => tab (eF.symm f) x a, rfl, rfl,
    fun f p => ⟨eF.symm f, p, rfl⟩,
    fun tab h01 f x a => h01 (eF.symm f) x a,
    fun tab₁ tab₂ x heq f => heq (eF.symm f),
    fun _ _ _ _ => rfl,
    fun {K} _ tab => ?_⟩
  unfold MaskedFactorHost.eval MaskedSys.eval
  let eY : (V → (Fin mu → Bool) → Bool) ≃ (Fin H.nVar → (Fin mu → Bool) → Bool) :=
    { toFun := fun y i => y (eV.symm i)
      invFun := fun y v => y (eV v)
      left_inv := fun y => by funext v x; simp
      right_inv := fun y => by funext i x; simp }
  rw [← Equiv.sum_comp eY]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.prod_comp eF]
  refine Finset.prod_congr rfl fun f _ => Finset.prod_congr rfl fun x _ => ?_
  have h1 : eF.symm (eF f) = f := eF.symm_apply_apply f
  have htab : ∀ (f' : F), f' = f →
      tab f' x (fun p => y (eV.symm (eV (S.portVar f' p))) (fun k => xor (x k) (S.portShift f' p k))) =
      tab f x (fun p => y (S.portVar f p) (fun k => xor (x k) (S.portShift f p k))) := by
    rintro f' rfl; simp
  exact htab (eF.symm (eF f)) h1

/-- Typed bit channels for a `CPUState prog w`. -/
inductive CPUWire (L w : ℕ) : Type
  | pc (k : Fin (L + 1))
  | reg (r : Fin 8) (j : Fin w)
  | halted
  | accepted
  deriving DecidableEq

def cpuWireEquiv (L w : ℕ) : CPUWire L w ≃ Fin (L + 1) ⊕ ((Fin 8 × Fin w) ⊕ Bool) where
  toFun
    | .pc k => Sum.inl k
    | .reg r j => Sum.inr (Sum.inl (r, j))
    | .halted => Sum.inr (Sum.inr false)
    | .accepted => Sum.inr (Sum.inr true)
  invFun
    | Sum.inl k => .pc k
    | Sum.inr (Sum.inl (r, j)) => .reg r j
    | Sum.inr (Sum.inr false) => .halted
    | Sum.inr (Sum.inr true) => .accepted
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | (⟨r, j⟩ | b)
    all_goals try rfl
    cases b <;> rfl

instance (L w : ℕ) : Fintype (CPUWire L w) := Fintype.ofEquiv _ (cpuWireEquiv L w).symm

lemma card_cpuWire (L w : ℕ) : Fintype.card (CPUWire L w) = L + 1 + 8 * w + 2 := by
  rw [Fintype.card_congr (cpuWireEquiv L w)]
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

/-- Typed bit channels for a `MemRec w ν`. -/
inductive RecWire (w ν : ℕ) : Type
  | inact
  | addr (j : Fin w)
  | time (j : Fin ν)
  | wr
  | val (j : Fin w)
  deriving DecidableEq

def recWireEquiv (w ν : ℕ) : RecWire w ν ≃ Bool ⊕ (Fin w ⊕ (Fin ν ⊕ Fin w)) where
  toFun
    | .inact => Sum.inl false
    | .wr => Sum.inl true
    | .addr j => Sum.inr (Sum.inl j)
    | .time j => Sum.inr (Sum.inr (Sum.inl j))
    | .val j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl false => .inact
    | Sum.inl true => .wr
    | Sum.inr (Sum.inl j) => .addr j
    | Sum.inr (Sum.inr (Sum.inl j)) => .time j
    | Sum.inr (Sum.inr (Sum.inr j)) => .val j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | (j | (j | j))
    all_goals try rfl
    cases b <;> rfl

instance (w ν : ℕ) : Fintype (RecWire w ν) := Fintype.ofEquiv _ (recWireEquiv w ν).symm

lemma card_recWire (w ν : ℕ) : Fintype.card (RecWire w ν) = 2 * w + ν + 2 := by
  rw [Fintype.card_congr (recWireEquiv w ν)]
  simp [Fintype.card_sum]
  omega

def cpuBit {prog : RAMProgram} {w : ℕ} (s : CPUState prog w) : CPUWire prog.length w → Bool
  | .pc k => decide (k = s.pc)
  | .reg r j => (s.regs r).getLsbD j.1
  | .halted => s.halted
  | .accepted => s.accepted

def recBit {w ν : ℕ} (r : MemRec w ν) : RecWire w ν → Bool
  | .inact => r.inact
  | .addr j => r.addr.getLsbD j.1
  | .time j => r.time j
  | .wr => r.wr
  | .val j => r.val.getLsbD j.1

def recOfBits {w ν : ℕ} (b : RecWire w ν → Bool) : MemRec w ν where
  inact := b .inact
  addr := BitVec.ofNat w (bitsToNat (fun j => b (.addr j)))
  time := fun j => b (.time j)
  wr := b .wr
  val := BitVec.ofNat w (bitsToNat (fun j => b (.val j)))

lemma recBit_recOfBits {w ν : ℕ} (b : RecWire w ν → Bool) (k : RecWire w ν) :
    recBit (recOfBits b) k = b k := by
  cases k with
  | inact => rfl
  | addr j => exact bitVec_ofNat_bitsToNat_getLsbD _ j
  | time j => rfl
  | wr => rfl
  | val j => exact bitVec_ofNat_bitsToNat_getLsbD _ j

lemma recOfBits_recBit {w ν : ℕ} (r : MemRec w ν) : recOfBits (recBit r) = r := by
  cases r with
  | mk inact addr time wr val =>
      unfold recOfBits recBit
      have ha : BitVec.ofNat w (bitsToNat (fun j : Fin w => addr.getLsbD j.1)) = addr := by
        rw [bitsToNat_bitVec_getLsbD]; exact BitVec.eq_of_toNat_eq (by simp)
      have hv : BitVec.ofNat w (bitsToNat (fun j : Fin w => val.getLsbD j.1)) = val := by
        rw [bitsToNat_bitVec_getLsbD]; exact BitVec.eq_of_toNat_eq (by simp)
      congr 1

/-- Priority-decode a raw bit vector `Fin (L + 1) → Bool` to a canonical `Fin (L + 1)`. -/
def decodePc : {L : ℕ} → (Fin (L + 1) → Bool) → Fin (L + 1)
  | 0, _ => 0
  | _ + 1, raw => if raw 0 then 0 else (decodePc (fun k => raw k.succ)).succ

lemma decodePc_oneHot {L : ℕ} (pc : Fin (L + 1)) :
    decodePc (fun k => decide (k = pc)) = pc := by
  induction L with
  | zero => exact Fin.ext (by have := pc.2; omega)
  | succ L ih =>
      refine Fin.cases ?_ ?_ pc
      · simp [decodePc]
      · intro pc'
        unfold decodePc
        have h0 : decide ((0 : Fin (L + 2)) = pc'.succ) = false :=
          decide_eq_false (Fin.succ_ne_zero pc').symm
        dsimp only
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have hfn : (fun k : Fin (L + 1) => decide (k.succ = pc'.succ)) =
            (fun k : Fin (L + 1) => decide (k = pc')) := by
          funext k; simp
        rw [hfn, ih pc']

def prefixAny {L : ℕ} (raw : Fin (L + 1) → Bool) (k : Fin (L + 1)) : Bool :=
  decide (∃ j : Fin (L + 1), j.1 < k.1 ∧ raw j = true)

lemma firstOneHot_eq_decodePc {L : ℕ} (raw : Fin (L + 1) → Bool) (k : Fin (L + 1)) :
    (if k.1 < L then !prefixAny raw k && raw k else !prefixAny raw k) =
      decide (k = decodePc raw) := by
  induction L with
  | zero =>
      have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
      subst hk0
      simp [decodePc, prefixAny]
  | succ L ih =>
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, prefixAny, Nat.not_lt_zero,
          false_and, exists_false, decide_false, Bool.not_false, Bool.true_and, decodePc]
        by_cases hr0 : raw 0 = true
        · simp [hr0]
        · have hrf : raw 0 = false := by cases h : raw 0 <;> simp_all
          simp [hrf, (Fin.succ_ne_zero _).symm]
      · intro j
        have hpref : prefixAny raw j.succ = (raw 0 || prefixAny (fun i => raw i.succ) j) := by
          unfold prefixAny
          cases hr0 : raw 0
          · simp only [Bool.false_or]
            congr 1; apply propext; constructor
            · rintro ⟨i, hi, hri⟩
              refine Fin.cases ?_ (fun i' hi' hri' => ⟨i', Nat.lt_of_succ_lt_succ hi', hri'⟩) i hi hri
              intro _ h0; rw [hr0] at h0; exact Bool.noConfusion h0
            · rintro ⟨i', hi', hri'⟩; exact ⟨i'.succ, Nat.succ_lt_succ hi', hri'⟩
          · simp only [Bool.true_or, decide_eq_true_eq]
            exact ⟨0, Nat.zero_lt_succ _, hr0⟩
        rw [hpref]
        unfold decodePc
        cases hr0 : raw 0
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Fin.val_succ,
            Nat.succ_lt_succ_iff, Fin.succ_inj]
          exact ih (fun i => raw i.succ) j
        · simp only [Bool.true_or, Bool.not_true, Bool.false_and, ↓reduceIte, ite_self]
          exact (decide_eq_false (Fin.succ_ne_zero _)).symm

/-- Linear-size `2 * L + 1` gate priority one-hot encoder for `pc : Fin (L + 1)`. -/
lemma cFirstOneHot_ex {nIn : ℕ} (L : ℕ) (c : WireCirc nIn)
    {rawS : (Fin nIn → Bool) → Fin (L + 1) → Bool}
    (wRaw : Fin (L + 1) → ℕ)
    (hwRaw : ∀ k, wRaw k < nIn + 1 + c.numGates)
    (hsRaw : ∀ x k, c.evalNat x (wRaw k) = rawS x k) :
    Nonempty (CVec c (L + 1) (fun x k => decide (k = decodePc (rawS x))) (2 * L + 1)) := by
  -- Step 1: build `seen : Fin (L + 1) → ℕ` in `L` gates computing `prefixAny (rawS x) k`.
  have hseen : ∀ m (hm : m ≤ L),
      ∃ (c1 : WireCirc nIn) (wSeen : Fin (m + 1) → ℕ),
        c.Extends c1 ∧ c1.numGates ≤ c.numGates + m ∧
        (∀ k : Fin (m + 1), wSeen k < nIn + 1 + c1.numGates) ∧
        (∀ x (k : Fin (m + 1)), c1.evalNat x (wSeen k) =
          prefixAny (rawS x) ⟨k.1, by omega⟩) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨c, fun _ => nIn, WireCirc.Extends.refl c, by simp, fun _ => by dsimp only; omega, fun x k => ?_⟩
        rw [c.evalNat_false]
        simp [prefixAny]
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨c1, w1, ext1, hb1, hw1, he1⟩
        let prevIdx : Fin (L + 1) := ⟨m, by omega⟩
        obtain ⟨g⟩ : Nonempty _ := ⟨cGate c1 (w1 (Fin.last m)) (wRaw prevIdx)
          (hw1 (Fin.last m)) (by have := hwRaw prevIdx; have := ext1.1; omega)
          (he1 · (Fin.last m))
          (fun x => (ext1.2 x _ (hwRaw prevIdx)).trans (hsRaw x prevIdx)) (· || ·)⟩
        refine ⟨g.circ, Fin.snoc w1 g.wire, ext1.trans g.ext, by have := g.hbound; omega, ?_, ?_⟩
        · intro k
          refine Fin.lastCases (by simp [g.hwire]) (fun j => ?_) k
          simp only [Fin.snoc_castSucc]; have := hw1 j; have := g.ext.1; omega
        · intro x k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Fin.snoc_last]
            rw [g.heval x]
            unfold prefixAny
            dsimp only [Fin.val_last]
            by_cases hex : ∃ j : Fin (L + 1), j.1 < m + 1 ∧ rawS x j = true
            · rw [decide_eq_true hex]
              rcases hex with ⟨j, hjlt, hjb⟩
              by_cases hjm : j.1 < m
              · rw [decide_eq_true ⟨j, hjm, hjb⟩]; rfl
              · have hjeq : j = prevIdx := Fin.ext (by dsimp [prevIdx]; omega)
                rw [hjeq] at hjb; rw [hjb]; simp
            · rw [decide_eq_false hex]
              have h1 : ¬ ∃ j : Fin (L + 1), j.1 < m ∧ rawS x j = true :=
                fun ⟨j, hj, hb⟩ => hex ⟨j, Nat.lt_succ_of_lt hj, hb⟩
              have h2 : rawS x prevIdx = false := by
                cases h : rawS x prevIdx
                · rfl
                · exact absurd ⟨prevIdx, Nat.lt_succ_self m, h⟩ hex
              rw [decide_eq_false h1, h2]; rfl
          · simp only [Fin.snoc_castSucc]
            exact (g.ext.2 x _ (hw1 j)).trans (he1 x j)
  rcases hseen L le_rfl with ⟨c1, wSeen, ext1, hb1, hwSeen, heSeen⟩
  obtain ⟨out⟩ := cBuildVec_ex c1 (L + 1) 1 (fun x k => decide (k = decodePc (rawS x)))
    (fun k c' hext => by
      by_cases hkl : k.1 < L
      · obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' (wSeen k) (wRaw k)
          (by have := hwSeen k; have := hext.1; omega)
          (by have := hwRaw k; have := ext1.1; have := hext.1; omega)
          (fun x => (hext.2 x _ (hwSeen k)).trans (heSeen x k))
          (fun x => ((ext1.trans hext).2 x _ (hwRaw k)).trans (hsRaw x k))
          (fun s r => !s && r)⟩
        exact ⟨{
          circ := g.circ, wire := g.wire, ext := g.ext, hbound := g.hbound, hwire := g.hwire
          heval := fun x => by
            rw [g.heval x, ← firstOneHot_eq_decodePc (rawS x) k, if_pos hkl] }⟩
      · obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' (wSeen k) nIn
          (by have := hwSeen k; have := hext.1; omega) (by omega)
          (fun x => (hext.2 x _ (hwSeen k)).trans (heSeen x k))
          (fun x => c'.evalNat_false x) (fun s _ => !s)⟩
        exact ⟨{
          circ := g.circ, wire := g.wire, ext := g.ext, hbound := g.hbound, hwire := g.hwire
          heval := fun x => by
            rw [g.heval x, ← firstOneHot_eq_decodePc (rawS x) k, if_neg hkl] }⟩)
  exact ⟨{
    circ := out.circ, wires := out.wires, ext := ext1.trans out.ext
    hbound := by have := out.hbound; omega
    hwires := out.hwires, heval := out.heval }⟩

/-- Typed inputs of the standalone single-step RAM circuit. -/
inductive RamInWire (L w : ℕ) : Type
  | cpu (b : CPUWire L w)
  | coin
  | readVal (j : Fin w)
  deriving DecidableEq

def ramInEquiv (L w : ℕ) : RamInWire L w ≃ CPUWire L w ⊕ (Unit ⊕ Fin w) where
  toFun
    | .cpu b => Sum.inl b
    | .coin => Sum.inr (Sum.inl ())
    | .readVal j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl b => .cpu b
    | Sum.inr (Sum.inl ()) => .coin
    | Sum.inr (Sum.inr j) => .readVal j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | (u | j) <;> rfl

instance (L w : ℕ) : Fintype (RamInWire L w) := Fintype.ofEquiv _ (ramInEquiv L w).symm

/-- Decode a `CPUState` from a `RamInWire` assignment via `decodePc`. -/
def ramInState (prog : RAMProgram) (w : ℕ) (e : RamInWire prog.length w ≃ Fin (Fintype.card (RamInWire prog.length w)))
    (x : Fin (Fintype.card (RamInWire prog.length w)) → Bool) : CPUState prog w where
  pc := decodePc (fun k => x (e (.cpu (.pc k))))
  regs := fun r => BitVec.ofNat w (bitsToNat (fun j => x (e (.cpu (.reg r j)))))
  halted := x (e (.cpu .halted))
  accepted := x (e (.cpu .accepted))

def ramInReadVal (prog : RAMProgram) (w : ℕ) (e : RamInWire prog.length w ≃ Fin (Fintype.card (RamInWire prog.length w)))
    (x : Fin (Fintype.card (RamInWire prog.length w)) → Bool) : BitVec w :=
  BitVec.ofNat w (bitsToNat (fun j => x (e (.readVal j))))

/-- Bundled standalone single-step RAM circuit. -/
structure StandaloneRamCirc (prog : RAMProgram) (w : ℕ) where
  eIn : RamInWire prog.length w ≃ Fin (Fintype.card (RamInWire prog.length w))
  circ : WireCirc (Fintype.card (RamInWire prog.length w))
  hbound : circ.numGates ≤ 30 * prog.length + 12 * w * w + (prog.length + 130) * w + 100
  wNext : CPUWire prog.length w → ℕ
  wCoinUsed : ℕ
  wIsLoadMem : ℕ
  wMemAct : ℕ
  wMemWr : ℕ
  wMemAddr : Fin w → ℕ
  wMemVal : Fin w → ℕ
  hwNext : ∀ b, wNext b < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwCoinUsed : wCoinUsed < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwIsLoadMem : wIsLoadMem < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwMemAct : wMemAct < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwMemWr : wMemWr < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwMemAddr : ∀ j, wMemAddr j < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  hwMemVal : ∀ j, wMemVal j < Fintype.card (RamInWire prog.length w) + 1 + circ.numGates
  heNext : ∀ x b, circ.evalNat x (wNext b) =
    cpuBit (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).next b
  heCoinUsed : ∀ x, circ.evalNat x wCoinUsed =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).coinUsed
  heIsLoadMem : ∀ x, circ.evalNat x wIsLoadMem =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).isLoadMem
  heMemAct : ∀ x, circ.evalNat x wMemAct =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).memAct
  heMemWr : ∀ x, circ.evalNat x wMemWr =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).memWr
  heMemAddr : ∀ x j, circ.evalNat x (wMemAddr j) =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).memAddr.getLsbD j.1
  heMemVal : ∀ x j, circ.evalNat x (wMemVal j) =
    (cpuStep prog (ramInState prog w eIn x) (x (eIn .coin)) (ramInReadVal prog w eIn x)).memVal.getLsbD j.1

lemma ramStepCirc_ex (prog : RAMProgram) (w : ℕ) : Nonempty (StandaloneRamCirc prog w) := by
  let eIn := Fintype.equivFin (RamInWire prog.length w)
  let nIn := Fintype.card (RamInWire prog.length w)
  let c0 := WireCirc.empty nIn
  let sSpec := ramInState prog w eIn
  let coinSpec : (Fin nIn → Bool) → Bool := fun x => x (eIn .coin)
  let readSpec := ramInReadVal prog w eIn
  obtain ⟨cleanPc⟩ := cFirstOneHot_ex prog.length c0
    (rawS := fun x k => x (eIn (.cpu (.pc k))))
    (fun k => (eIn (.cpu (.pc k))).1)
    (fun k => by have := (eIn (.cpu (.pc k))).2; omega)
    (fun x k => WireCirc.evalNat_input c0 x _ (eIn (.cpu (.pc k))).2)
  obtain ⟨dec⟩ := cRamDecode_ex prog w cleanPc.circ (sSpec := sSpec)
    cleanPc.wires (fun r j => (eIn (.cpu (.reg r j))).1)
    cleanPc.hwires
    (fun r j => by have := (eIn (.cpu (.reg r j))).2; omega)
    cleanPc.heval
    (fun x r j => by
      rw [WireCirc.evalNat_input _ x _ (eIn (.cpu (.reg r j))).2]
      dsimp only [sSpec, ramInState]
      simp only [Fin.eta]
      exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => x (eIn (.cpu (.reg r j)))) j).symm)
  obtain ⟨fin⟩ := cRamFinish_ex prog w cleanPc.circ (sSpec := sSpec) (coinSpec := coinSpec)
    (readSpec := readSpec) dec dec.circ (WireCirc.Extends.refl dec.circ)
    cleanPc.wires (fun r j => (eIn (.cpu (.reg r j))).1)
    (eIn (.cpu .halted)).1 (eIn (.cpu .accepted)).1 (eIn .coin).1
    (fun j => (eIn (.readVal j)).1)
    (fun k => by have := cleanPc.hwires k; have := dec.ext.1; omega)
    (fun r j => by have := (eIn (.cpu (.reg r j))).2; omega)
    (by have := (eIn (.cpu .halted)).2; omega)
    (by have := (eIn (.cpu .accepted)).2; omega)
    (by have := (eIn .coin).2; omega)
    (fun j => by have := (eIn (.readVal j)).2; omega)
    (fun x k => (dec.ext.2 x _ (cleanPc.hwires k)).trans (cleanPc.heval x k))
    (fun x r j => by
      rw [WireCirc.evalNat_input _ x _ (eIn (.cpu (.reg r j))).2]
      dsimp only [sSpec, ramInState]
      simp only [Fin.eta]
      exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => x (eIn (.cpu (.reg r j)))) j).symm)
    (fun x => WireCirc.evalNat_input _ x _ (eIn (.cpu .halted)).2)
    (fun x => WireCirc.evalNat_input _ x _ (eIn (.cpu .accepted)).2)
    (fun x => WireCirc.evalNat_input _ x _ (eIn .coin).2)
    (fun x j => by
      rw [WireCirc.evalNat_input _ x _ (eIn (.readVal j)).2]
      dsimp only [readSpec, ramInReadVal]
      simp only [Fin.eta]
      exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => x (eIn (.readVal j))) j).symm)
  exact ⟨{
    eIn := eIn
    circ := fin.circ
    hbound := by
      have h1 := cleanPc.hbound; have h2 := dec.hbound; have h3 := fin.hbound
      have hm : (prog.length + 50) * w + 80 * w = (prog.length + 130) * w := by ring
      simp only [c0, WireCirc.empty] at h1
      omega
    wNext := fun b => match b with
      | .pc k => fin.wNextPc k
      | .reg r j => fin.wNextRegs r j
      | .halted => fin.wNextHalted
      | .accepted => fin.wNextAccepted
    wCoinUsed := fin.wCoinUsed, wIsLoadMem := fin.wIsLoadMem
    wMemAct := fin.wMemAct, wMemWr := fin.wMemWr
    wMemAddr := fin.wMemAddr, wMemVal := fin.wMemVal
    hwNext := fun b => by cases b with
      | pc k => exact fin.hwNextPc k
      | reg r j => exact fin.hwNextRegs r j
      | halted => exact fin.hwNextHalted
      | accepted => exact fin.hwNextAccepted
    hwCoinUsed := fin.hwCoinUsed, hwIsLoadMem := fin.hwIsLoadMem
    hwMemAct := fin.hwMemAct, hwMemWr := fin.hwMemWr
    hwMemAddr := fin.hwMemAddr, hwMemVal := fin.hwMemVal
    heNext := fun x b => by cases b with
      | pc k => exact fin.heNextPc x k
      | reg r j => exact fin.heNextRegs x r j
      | halted => exact fin.heNextHalted x
      | accepted => exact fin.heNextAccepted x
    heCoinUsed := fin.heCoinUsed, heIsLoadMem := fin.heIsLoadMem
    heMemAct := fin.heMemAct, heMemWr := fin.heMemWr
    heMemAddr := fin.heMemAddr, heMemVal := fin.heMemVal }⟩

/-- Pure local Batcher comparator selecting between `self` and `partner`. -/
def bitonicCmp {w ν : ℕ} (asc isHi : Bool) (self partner : MemRec w ν) : MemRec w ν :=
  let lo := if isHi then partner else self
  let hi := if isHi then self else partner
  let swap := if asc then decide (recKey hi < recKey lo) else decide (recKey lo < recKey hi)
  if swap then partner else self

lemma bitonicCmp_eq_step {w ν : ℕ} (pq : Fin ν × Fin ν)
    (f : (Fin ν → Bool) → MemRec w ν) (x : Fin ν → Bool) :
    bitonicCmp (bitonicAsc ν pq.1 x) (x pq.2) (f x) (f (fun j => xor (x j) (bitonicMask pq.2 j))) =
      bitonicStep recKey pq f x := by
  unfold bitonicCmp bitonicStep
  dsimp only
  cases x pq.2 <;> simp

/-- Typed inputs of the standalone Batcher comparator circuit. -/
inductive BatchInWire (w ν : ℕ) : Type
  | asc
  | isHi
  | self (b : RecWire w ν)
  | partner (b : RecWire w ν)
  deriving DecidableEq

def batchInEquiv (w ν : ℕ) : BatchInWire w ν ≃ Bool ⊕ (RecWire w ν ⊕ RecWire w ν) where
  toFun
    | .asc => Sum.inl false
    | .isHi => Sum.inl true
    | .self b => Sum.inr (Sum.inl b)
    | .partner b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl false => .asc
    | Sum.inl true => .isHi
    | Sum.inr (Sum.inl b) => .self b
    | Sum.inr (Sum.inr b) => .partner b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | (r | r)
    all_goals try rfl
    cases b <;> rfl

instance (w ν : ℕ) : Fintype (BatchInWire w ν) := Fintype.ofEquiv _ (batchInEquiv w ν).symm

/-- Bundled standalone Batcher comparator circuit. -/
structure StandaloneBatchCirc (w ν : ℕ) where
  eIn : BatchInWire w ν ≃ Fin (Fintype.card (BatchInWire w ν))
  circ : WireCirc (Fintype.card (BatchInWire w ν))
  hbound : circ.numGates ≤ 40 * (w + ν + 1)
  wOut : RecWire w ν → ℕ
  hwOut : ∀ b, wOut b < Fintype.card (BatchInWire w ν) + 1 + circ.numGates
  heOut : ∀ x b, circ.evalNat x (wOut b) =
    recBit (bitonicCmp (x (eIn .asc)) (x (eIn .isHi))
      (recOfBits (fun k => x (eIn (.self k))))
      (recOfBits (fun k => x (eIn (.partner k))))) b

lemma batcherStepCirc_ex (w ν : ℕ) : Nonempty (StandaloneBatchCirc w ν) := by
  let eIn := Fintype.equivFin (BatchInWire w ν)
  let nIn := Fintype.card (BatchInWire w ν)
  let c0 := WireCirc.empty nIn
  let selfRec (x : Fin nIn → Bool) : MemRec w ν := recOfBits (fun k => x (eIn (.self k)))
  let partRec (x : Fin nIn → Bool) : MemRec w ν := recOfBits (fun k => x (eIn (.partner k)))
  let keyWireOf (mk : RecWire w ν → BatchInWire w ν) (k : Fin (ν + w + 1)) : ℕ :=
    if h1 : k.1 < ν then (eIn (mk (.time ⟨k.1, h1⟩))).1
    else if h2 : k.1 < ν + w then (eIn (mk (.addr ⟨k.1 - ν, by omega⟩))).1
    else (eIn (mk .inact)).1
  have hkeyW : ∀ mk k, keyWireOf mk k < nIn + 1 + c0.numGates := by
    intro mk k; dsimp only [keyWireOf]
    split_ifs <;> exact Nat.lt_of_lt_of_le (Fin.is_lt _) (by omega)
  have hkeyEval : ∀ (mk : RecWire w ν → BatchInWire w ν) (x : Fin nIn → Bool) (k : Fin (ν + w + 1)),
      c0.evalNat x (keyWireOf mk k) = recKeyBits (recOfBits (fun r => x (eIn (mk r)))) k := by
    intro mk x k
    dsimp only [keyWireOf, recKeyBits]
    by_cases h1 : k.1 < ν
    · rw [dif_pos h1, dif_pos h1, WireCirc.evalNat_input _ x _ (eIn _).2]; simp only [Fin.eta]; rfl
    · by_cases h2 : k.1 < ν + w
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, WireCirc.evalNat_input _ x _ (eIn _).2]
        dsimp only [recOfBits]; simp only [Fin.eta]
        exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => x (eIn (mk (.addr j)))) ⟨k.1 - ν, by omega⟩).symm
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, WireCirc.evalNat_input _ x _ (eIn _).2]
        simp only [Fin.eta]; rfl
  let wAsc := (eIn .asc).1
  let wIsHi := (eIn .isHi).1
  let wSelfKey := keyWireOf BatchInWire.self
  let wPartKey := keyWireOf BatchInWire.partner
  -- `loKey = if isHi then partKey else selfKey`
  obtain ⟨loKey⟩ : Nonempty _ := ⟨cMuxVec c0 wIsHi wSelfKey wPartKey
    (by have := (eIn .isHi).2; omega) (hkeyW _) (hkeyW _)
    (fun x => WireCirc.evalNat_input c0 x _ (eIn .isHi).2)
    (fun x k => hkeyEval BatchInWire.self x k)
    (fun x k => hkeyEval BatchInWire.partner x k)⟩
  -- `hiKey = if isHi then selfKey else partKey`
  obtain ⟨hiKey⟩ : Nonempty _ := ⟨cMuxVec loKey.circ wIsHi wPartKey wSelfKey
    (by have := (eIn .isHi).2; have := loKey.ext.1; omega)
    (fun k => by dsimp only [wPartKey]; have := hkeyW BatchInWire.partner k; have := loKey.ext.1; omega)
    (fun k => by dsimp only [wSelfKey]; have := hkeyW BatchInWire.self k; have := loKey.ext.1; omega)
    (fun x => WireCirc.evalNat_input loKey.circ x _ (eIn .isHi).2)
    (fun x k => (loKey.ext.2 x _ (hkeyW _ k)).trans (hkeyEval BatchInWire.partner x k))
    (fun x k => (loKey.ext.2 x _ (hkeyW _ k)).trans (hkeyEval BatchInWire.self x k))⟩
  obtain ⟨ltHiLo⟩ : Nonempty _ := ⟨cLtVec hiKey.circ hiKey.wires loKey.wires
    hiKey.hwires (fun k => by have := loKey.hwires k; have := hiKey.ext.1; omega)
    hiKey.heval (fun x k => (hiKey.ext.2 x _ (loKey.hwires k)).trans (loKey.heval x k))⟩
  have eLoLt : loKey.circ.Extends ltHiLo.circ := hiKey.ext.trans ltHiLo.ext
  obtain ⟨ltLoHi⟩ : Nonempty _ := ⟨cLtVec ltHiLo.circ loKey.wires hiKey.wires
    (fun k => by have := loKey.hwires k; have := eLoLt.1; omega)
    (fun k => by have := hiKey.hwires k; have := ltHiLo.ext.1; omega)
    (fun x k => (eLoLt.2 x _ (loKey.hwires k)).trans (loKey.heval x k))
    (fun x k => (ltHiLo.ext.2 x _ (hiKey.hwires k)).trans (hiKey.heval x k))⟩
  obtain ⟨swapW⟩ : Nonempty _ := ⟨cMux ltLoHi.circ wAsc ltLoHi.wire ltHiLo.wire
    (by have := (eIn .asc).2; omega) ltLoHi.hwire
    (by have := ltHiLo.hwire; have := ltLoHi.ext.1; omega)
    (fun x => WireCirc.evalNat_input _ x _ (eIn .asc).2)
    ltLoHi.heval
    (fun x => (ltLoHi.ext.2 x _ ltHiLo.hwire).trans (ltHiLo.heval x))⟩
  let eRec := Fintype.equivFin (RecWire w ν)
  obtain ⟨outVec⟩ : Nonempty _ := ⟨cMuxVec swapW.circ swapW.wire
    (fun i => (eIn (.self (eRec.symm i))).1)
    (fun i => (eIn (.partner (eRec.symm i))).1)
    swapW.hwire
    (fun i => by have := (eIn (.self (eRec.symm i))).2; omega)
    (fun i => by have := (eIn (.partner (eRec.symm i))).2; omega)
    swapW.heval
    (fun x i => WireCirc.evalNat_input _ x _ (eIn _).2)
    (fun x i => WireCirc.evalNat_input _ x _ (eIn _).2)⟩
  exact ⟨{
    eIn := eIn
    circ := outVec.circ
    hbound := by
      have h1 := loKey.hbound; have h2 := hiKey.hbound; have h3 := ltHiLo.hbound
      have h4 := ltLoHi.hbound; have h5 := swapW.hbound; have h6 := outVec.hbound
      have hcard : Fintype.card (RecWire w ν) = 2 * w + ν + 2 := card_recWire w ν
      simp only [c0, WireCirc.empty] at h1
      omega
    wOut := fun b => outVec.wires (eRec b)
    hwOut := fun b => outVec.hwires (eRec b)
    heOut := fun x b => by
      rw [outVec.heval x (eRec b)]
      simp only [Fin.eta, Equiv.symm_apply_apply]
      unfold bitonicCmp
      dsimp only
      have hlo_eq : (fun k => if x (eIn .isHi) = true then
            recKeyBits (partRec x) k else recKeyBits (selfRec x) k) =
          recKeyBits (if x (eIn .isHi) = true then partRec x else selfRec x) := by
        cases x (eIn .isHi) <;> rfl
      have hhi_eq : (fun k => if x (eIn .isHi) = true then
            recKeyBits (selfRec x) k else recKeyBits (partRec x) k) =
          recKeyBits (if x (eIn .isHi) = true then selfRec x else partRec x) := by
        cases x (eIn .isHi) <;> rfl
      rw [hlo_eq, hhi_eq]
      change (if (if x (eIn .asc) = true then
            decide (recKey (if x (eIn .isHi) = true then selfRec x else partRec x) <
                    recKey (if x (eIn .isHi) = true then partRec x else selfRec x))
          else
            decide (recKey (if x (eIn .isHi) = true then partRec x else selfRec x) <
                    recKey (if x (eIn .isHi) = true then selfRec x else partRec x))) = true then
          x (eIn (.partner b)) else x (eIn (.self b))) =
        recBit (if (if x (eIn .asc) = true then
            decide (recKey (if x (eIn .isHi) = true then selfRec x else partRec x) <
                    recKey (if x (eIn .isHi) = true then partRec x else selfRec x))
          else
            decide (recKey (if x (eIn .isHi) = true then partRec x else selfRec x) <
                    recKey (if x (eIn .isHi) = true then selfRec x else partRec x))) = true then
          partRec x else selfRec x) b
      cases (if x (eIn .asc) = true then
          decide (recKey (if x (eIn .isHi) = true then selfRec x else partRec x) <
                  recKey (if x (eIn .isHi) = true then partRec x else selfRec x))
        else
          decide (recKey (if x (eIn .isHi) = true then partRec x else selfRec x) <
                  recKey (if x (eIn .isHi) = true then selfRec x else partRec x)))
      · exact (recBit_recOfBits (fun k => x (eIn (.self k))) b).symm
      · exact (recBit_recOfBits (fun k => x (eIn (.partner k))) b).symm }⟩

/-- Typed inputs of the standalone adjacent-row memory checker circuit. -/
inductive CheckInWire (w ν : ℕ) : Type
  | hasPrev
  | prev (b : RecWire w ν)
  | curr (b : RecWire w ν)
  deriving DecidableEq

def checkInEquiv (w ν : ℕ) : CheckInWire w ν ≃ Unit ⊕ (RecWire w ν ⊕ RecWire w ν) where
  toFun
    | .hasPrev => Sum.inl ()
    | .prev b => Sum.inr (Sum.inl b)
    | .curr b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl () => .hasPrev
    | Sum.inr (Sum.inl b) => .prev b
    | Sum.inr (Sum.inr b) => .curr b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with u | (r | r) <;> rfl

instance (w ν : ℕ) : Fintype (CheckInWire w ν) := Fintype.ofEquiv _ (checkInEquiv w ν).symm

/-- Bundled standalone adjacent-row memory checker circuit. -/
structure StandaloneCheckCirc (w ν : ℕ) where
  eIn : CheckInWire w ν ≃ Fin (Fintype.card (CheckInWire w ν))
  circ : WireCirc (Fintype.card (CheckInWire w ν))
  hbound : circ.numGates ≤ 6 * w + 10
  wOk : ℕ
  hwOk : wOk < Fintype.card (CheckInWire w ν) + 1 + circ.numGates
  heOk : ∀ x, circ.evalNat x wOk =
    memPairOk (x (eIn .hasPrev))
      (recOfBits (fun k => x (eIn (.prev k))))
      (recOfBits (fun k => x (eIn (.curr k))))

lemma memCheckCirc_ex (w ν : ℕ) : Nonempty (StandaloneCheckCirc w ν) := by
  let eIn := Fintype.equivFin (CheckInWire w ν)
  let nIn := Fintype.card (CheckInWire w ν)
  let c0 := WireCirc.empty nIn
  let prevR (x : Fin nIn → Bool) : MemRec w ν := recOfBits (fun k => x (eIn (.prev k)))
  let currR (x : Fin nIn → Bool) : MemRec w ν := recOfBits (fun k => x (eIn (.curr k)))
  obtain ⟨skip⟩ : Nonempty _ := ⟨cGate c0 (eIn (.curr .inact)).1 (eIn (.curr .wr)).1
    (by have := (eIn (.curr .inact)).2; omega) (by have := (eIn (.curr .wr)).2; omega)
    (fun x => WireCirc.evalNat_input c0 x _ (eIn (.curr .inact)).2)
    (fun x => WireCirc.evalNat_input c0 x _ (eIn (.curr .wr)).2) (· || ·)⟩
  obtain ⟨eqAddr⟩ : Nonempty _ := ⟨cEqVec skip.circ
    (fun j => (eIn (.prev (.addr j))).1) (fun j => (eIn (.curr (.addr j))).1)
    (fun j => by have := (eIn (.prev (.addr j))).2; omega)
    (fun j => by have := (eIn (.curr (.addr j))).2; omega)
    (fun x j => WireCirc.evalNat_input _ x _ (eIn _).2)
    (fun x j => WireCirc.evalNat_input _ x _ (eIn _).2)⟩
  obtain ⟨g1⟩ : Nonempty _ := ⟨cGate eqAddr.circ (eIn (.prev .inact)).1 eqAddr.wire
    (by have := (eIn (.prev .inact)).2; omega) eqAddr.hwire
    (fun x => WireCirc.evalNat_input _ x _ (eIn (.prev .inact)).2)
    eqAddr.heval (fun p e => !p && e)⟩
  obtain ⟨sameAddr⟩ : Nonempty _ := ⟨cGate g1.circ (eIn .hasPrev).1 g1.wire
    (by have := (eIn .hasPrev).2; omega) g1.hwire
    (fun x => WireCirc.evalNat_input _ x _ (eIn .hasPrev).2) g1.heval (· && ·)⟩
  obtain ⟨eqVal⟩ : Nonempty _ := ⟨cEqVec sameAddr.circ
    (fun j => (eIn (.curr (.val j))).1) (fun j => (eIn (.prev (.val j))).1)
    (fun j => by have := (eIn (.curr (.val j))).2; omega)
    (fun j => by have := (eIn (.prev (.val j))).2; omega)
    (fun x j => WireCirc.evalNat_input _ x _ (eIn _).2)
    (fun x j => WireCirc.evalNat_input _ x _ (eIn _).2)⟩
  obtain ⟨valZero⟩ : Nonempty _ := ⟨cEqConst eqVal.circ
    (fun j => (eIn (.curr (.val j))).1) (fun _ => false)
    (fun j => by have := (eIn (.curr (.val j))).2; omega)
    (fun x j => WireCirc.evalNat_input _ x _ (eIn _).2)⟩
  have eSameVZ : sameAddr.circ.Extends valZero.circ := eqVal.ext.trans valZero.ext
  obtain ⟨rdOk⟩ : Nonempty _ := ⟨cMux valZero.circ sameAddr.wire valZero.wire eqVal.wire
    (by have := sameAddr.hwire; have := eSameVZ.1; omega) valZero.hwire
    (by have := eqVal.hwire; have := valZero.ext.1; omega)
    (fun x => (eSameVZ.2 x _ sameAddr.hwire).trans (sameAddr.heval x))
    valZero.heval
    (fun x => (valZero.ext.2 x _ eqVal.hwire).trans (eqVal.heval x))⟩
  have eSkipRd : skip.circ.Extends rdOk.circ :=
    eqAddr.ext.trans (g1.ext.trans (sameAddr.ext.trans (eqVal.ext.trans (valZero.ext.trans rdOk.ext))))
  obtain ⟨okW⟩ : Nonempty _ := ⟨cGate rdOk.circ skip.wire rdOk.wire
    (by have := skip.hwire; have := eSkipRd.1; omega) rdOk.hwire
    (fun x => (eSkipRd.2 x _ skip.hwire).trans (skip.heval x)) rdOk.heval (· || ·)⟩
  exact ⟨{
    eIn := eIn
    circ := okW.circ
    hbound := by
      have h1 := skip.hbound; have h2 := eqAddr.hbound; have h3 := g1.hbound
      have h4 := sameAddr.hbound; have h5 := eqVal.hbound; have h6 := valZero.hbound
      have h7 := rdOk.hbound; have h8 := okW.hbound
      simp only [c0, WireCirc.empty] at h1
      omega
    wOk := okW.wire
    hwOk := okW.hwire
    heOk := fun x => by
      rw [okW.heval x]
      simp only [Fin.eta]
      unfold memPairOk
      have haddr_iff : ((fun j : Fin w => x (eIn (.prev (.addr j)))) =
            (fun j : Fin w => x (eIn (.curr (.addr j))))) ↔ (prevR x).addr = (currR x).addr := by
        constructor
        · intro h; dsimp [prevR, currR, recOfBits]; rw [h]
        · intro h; funext j
          have h1 := congrArg (fun v : BitVec w => v.getLsbD j.1) h
          dsimp only [prevR, currR, recOfBits] at h1
          rwa [bitVec_ofNat_bitsToNat_getLsbD, bitVec_ofNat_bitsToNat_getLsbD] at h1
      have hval_iff : ((fun j : Fin w => x (eIn (.curr (.val j)))) =
            (fun j : Fin w => x (eIn (.prev (.val j))))) ↔ (currR x).val = (prevR x).val := by
        constructor
        · intro h; dsimp [prevR, currR, recOfBits]; rw [h]
        · intro h; funext j
          have h1 := congrArg (fun v : BitVec w => v.getLsbD j.1) h
          dsimp only [prevR, currR, recOfBits] at h1
          rwa [bitVec_ofNat_bitsToNat_getLsbD, bitVec_ofNat_bitsToNat_getLsbD] at h1
      have hzero_iff : ((fun j : Fin w => x (eIn (.curr (.val j)))) = fun _ => false) ↔
            (currR x).val = 0 := by
        constructor
        · intro h; dsimp [currR, recOfBits]; rw [h]; simp [bitsToNat]
        · intro h; funext j
          have h1 := congrArg (fun v : BitVec w => v.getLsbD j.1) h
          dsimp only [currR, recOfBits] at h1
          rw [bitVec_ofNat_bitsToNat_getLsbD] at h1; simpa using h1
      have hdecA : decide ((fun j : Fin w => x (eIn (.prev (.addr j)))) =
            (fun j : Fin w => x (eIn (.curr (.addr j))))) = decide ((prevR x).addr = (currR x).addr) :=
        Bool.eq_iff_iff.mpr (by simp [haddr_iff])
      have hdecV : decide ((fun j : Fin w => x (eIn (.curr (.val j)))) =
            (fun j : Fin w => x (eIn (.prev (.val j))))) = decide ((currR x).val = (prevR x).val) :=
        Bool.eq_iff_iff.mpr (by simp [hval_iff])
      have hdecZ : decide ((fun j : Fin w => x (eIn (.curr (.val j)))) = fun _ => false) =
            decide ((currR x).val = 0) :=
        Bool.eq_iff_iff.mpr (by simp [hzero_iff])
      rw [hdecA, hdecV, hdecZ]
      change ((x (eIn (.curr .inact)) || x (eIn (.curr .wr))) ||
        (if (x (eIn .hasPrev) && (!x (eIn (.prev .inact)) && decide ((prevR x).addr = (currR x).addr))) = true
         then decide ((currR x).val = (prevR x).val) else decide ((currR x).val = 0))) =
        (if (x (eIn (.curr .inact)) || x (eIn (.curr .wr))) = true then true
         else if ((x (eIn .hasPrev) && !x (eIn (.prev .inact))) && decide ((prevR x).addr = (currR x).addr)) = true
         then decide ((currR x).val = (prevR x).val) else decide ((currR x).val = 0))
      rw [Bool.and_assoc]
      cases (x (eIn (.curr .inact)) || x (eIn (.curr .wr))) <;> rfl }⟩

/-! ### Section 8C: Trace `MaskedSys`, Bijection with `ramAcceptCount`, and Proof of Part (2) -/

/-- Map any wire index `w < nIn + 1 + C.numGates` of a `WireCirc nIn` into a variable type `V`. -/
def circWireVar {V : Type} {nIn : ℕ} (C : WireCirc nIn)
    (inVar : Fin nIn → V) (falseVar : V) (gateVar : Fin C.numGates → V) (w : ℕ) : V :=
  if h1 : w < nIn then inVar ⟨w, h1⟩
  else if _h2 : w = nIn then falseVar
  else if h3 : w - (nIn + 1) < C.numGates then gateVar ⟨w - (nIn + 1), h3⟩
  else falseVar

lemma circWireVar_evalNat {V : Type} {nIn : ℕ} (C : WireCirc nIn)
    (inVar : Fin nIn → V) (falseVar : V) (gateVar : Fin C.numGates → V)
    (val : V → Bool) (hF : val falseVar = false)
    (hg : ∀ i : Fin C.numGates, val (gateVar i) = C.eval (fun j => val (inVar j)) ⟨nIn + 1 + i.1, by omega⟩)
    (w : ℕ) (hw : w < nIn + 1 + C.numGates) :
    val (circWireVar C inVar falseVar gateVar w) = C.evalNat (fun j => val (inVar j)) w := by
  unfold circWireVar
  by_cases h1 : w < nIn
  · rw [dif_pos h1, WireCirc.evalNat_input C _ w h1]
  · rw [dif_neg h1]
    by_cases h2 : w = nIn
    · rw [dif_pos h2, h2, hF, C.evalNat_false]
    · rw [dif_neg h2]
      have h3 : w - (nIn + 1) < C.numGates := by omega
      rw [dif_pos h3, hg ⟨w - (nIn + 1), h3⟩]
      unfold WireCirc.evalNat
      rw [dif_pos hw]
      congr 1; exact Fin.ext (by dsimp; omega)

lemma circWireVar_prod_iff {V : Type} {nIn : ℕ} (C : WireCirc nIn)
    (inVar : Fin nIn → V) (falseVar : V) (gateVar : Fin C.numGates → V)
    (val : V → Bool) (hF : val falseVar = false) :
    (∀ i : Fin C.numGates,
      val (gateVar i) =
        C.fn i (val (circWireVar C inVar falseVar gateVar (C.in1 i)))
               (val (circWireVar C inVar falseVar gateVar (C.in2 i)))) ↔
    (∀ i : Fin C.numGates,
      val (gateVar i) = C.eval (fun j => val (inVar j)) ⟨nIn + 1 + i.1, by omega⟩) := by
  constructor
  · intro h
    have hind : ∀ k (hk : k < C.numGates),
        val (gateVar ⟨k, hk⟩) = C.eval (fun j => val (inVar j)) ⟨nIn + 1 + k, by omega⟩ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro hk
          have hwire : ∀ w, w < nIn + 1 + k →
              val (circWireVar C inVar falseVar gateVar w) = C.evalNat (fun j => val (inVar j)) w := by
            intro w hw
            unfold circWireVar
            by_cases h1 : w < nIn
            · rw [dif_pos h1, WireCirc.evalNat_input C _ w h1]
            · rw [dif_neg h1]
              by_cases h2 : w = nIn
              · rw [dif_pos h2, h2, hF, C.evalNat_false]
              · rw [dif_neg h2]
                have h3 : w - (nIn + 1) < C.numGates := by omega
                rw [dif_pos h3, ih (w - (nIn + 1)) (by omega) h3]
                unfold WireCirc.evalNat
                rw [dif_pos (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
          have hgate := h ⟨k, hk⟩
          rw [hwire (C.in1 ⟨k, hk⟩) (C.hin1 ⟨k, hk⟩),
              hwire (C.in2 ⟨k, hk⟩) (C.hin2 ⟨k, hk⟩)] at hgate
          rw [hgate, ← WireCirc.evalNat_gate C (fun j => val (inVar j)) ⟨k, hk⟩]
          unfold WireCirc.evalNat
          rw [dif_pos (by omega)]
    intro i; exact hind i.1 i.2
  · intro h i
    have h1 := circWireVar_evalNat C inVar falseVar gateVar val hF h (C.in1 i) (by have := C.hin1 i; omega)
    have h2 := circWireVar_evalNat C inVar falseVar gateVar val hF h (C.in2 i) (by have := C.hin2 i; omega)
    rw [h1, h2, ← WireCirc.evalNat_gate C (fun j => val (inVar j)) i, h i]
    unfold WireCirc.evalNat
    rw [dif_pos (by omega)]

lemma cpuStep_not_memAct (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (coin : Bool)
    (readVal : BitVec w) (h : (cpuStep prog s coin readVal).memAct = false) :
    (cpuStep prog s coin readVal).memAddr = 0 ∧
    (cpuStep prog s coin readVal).memWr = false ∧
    (cpuStep prog s coin readVal).memVal = 0 := by
  unfold cpuStep at h ⊢
  cases hh : s.halted
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hpc : s.pc.1 < prog.length
    · simp only [hpc, ↓reduceDIte] at h ⊢
      generalize prog[s.pc.1]'hpc = instr at h ⊢
      cases instr <;> simp_all
    · simp [hpc]
  · simp

lemma cpuStep_isLoadMem_indep (prog : RAMProgram) {w : ℕ} (s : CPUState prog w) (coin : Bool)
    (r₁ r₂ : BitVec w) :
    (cpuStep prog s coin r₁).isLoadMem = (cpuStep prog s coin r₂).isLoadMem := by
  rw [(cpuStep_flags_eq prog s coin r₁).2.2.2.1, (cpuStep_flags_eq prog s coin r₂).2.2.2.1]

/-- Typed variables of the XOR-shifted trace `MaskedSys`. -/
inductive TraceVar (L w ν S nGRam nGBatch nGCheck : ℕ) : Type
  | constFalse
  | cpu (b : CPUWire L w)
  | coin
  | readVal (j : Fin w)
  | ramGate (i : Fin nGRam)
  | mrec (s : Fin (S + 1)) (b : RecWire w ν)
  | partner (s : Fin S) (b : RecWire w ν)
  | batchAsc (s : Fin S)
  | batchIsHi (s : Fin S)
  | batchGate (s : Fin S) (i : Fin nGBatch)
  | prevSorted (b : RecWire w ν)
  | checkHasPrev
  | checkGate (i : Fin nGCheck)
  deriving DecidableEq

def traceVarEquiv (L w ν S nGRam nGBatch nGCheck : ℕ) :
    TraceVar L w ν S nGRam nGBatch nGCheck ≃
      (Unit ⊕ CPUWire L w ⊕ Unit ⊕ Fin w ⊕ Fin nGRam) ⊕
      ((Fin (S + 1) × RecWire w ν) ⊕ (Fin S × RecWire w ν) ⊕ Fin S ⊕ Fin S ⊕
       (Fin S × Fin nGBatch) ⊕ RecWire w ν ⊕ Unit ⊕ Fin nGCheck) where
  toFun
    | .constFalse => Sum.inl (Sum.inl ())
    | .cpu b => Sum.inl (Sum.inr (Sum.inl b))
    | .coin => Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))
    | .readVal j => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    | .ramGate i => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
    | .mrec s b => Sum.inr (Sum.inl (s, b))
    | .partner s b => Sum.inr (Sum.inr (Sum.inl (s, b)))
    | .batchAsc s => Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
    | .batchIsHi s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
    | .batchGate s i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i))))))
    | .prevSorted b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))
    | .checkHasPrev => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    | .checkGate i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
  invFun
    | Sum.inl (Sum.inl ()) => .constFalse
    | Sum.inl (Sum.inr (Sum.inl b)) => .cpu b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => .coin
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .readVal j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => .ramGate i
    | Sum.inr (Sum.inl (s, b)) => .mrec s b
    | Sum.inr (Sum.inr (Sum.inl (s, b))) => .partner s b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => .batchAsc s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))) => .batchIsHi s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i)))))) => .batchGate s i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))) => .prevSorted b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) => .checkHasPrev
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) => .checkGate i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (u | b | u | j | i) | (⟨s, b⟩ | ⟨s, b⟩ | s | s | ⟨s, i⟩ | b | u | i) <;> rfl

instance (L w ν S nGRam nGBatch nGCheck : ℕ) :
    Fintype (TraceVar L w ν S nGRam nGBatch nGCheck) :=
  Fintype.ofEquiv _ (traceVarEquiv L w ν S nGRam nGBatch nGCheck).symm

lemma card_traceVar (L w ν S nGRam nGBatch nGCheck : ℕ) :
    Fintype.card (TraceVar L w ν S nGRam nGBatch nGCheck) =
      1 + (L + 1 + 8 * w + 2) + 1 + w + nGRam +
      (S + 1) * (2 * w + ν + 2) + S * (2 * w + ν + 2) + S + S +
      S * nGBatch + (2 * w + ν + 2) + 1 + nGCheck := by
  rw [Fintype.card_congr (traceVarEquiv L w ν S nGRam nGBatch nGCheck)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    card_cpuWire, card_recWire]
  ring

/-- Typed factors of the XOR-shifted trace `MaskedSys`. -/
inductive TraceFac (L w ν S nGRam nGBatch nGCheck : ℕ) : Type
  | pinConstFalse
  | pinCpuInit (b : CPUWire L w)
  | cpuCarry (k : Fin ν) (b : CPUWire L w)
  | pinAccept
  | ramGate (i : Fin nGRam)
  | coinCheck
  | readValCheck (j : Fin w)
  | rec0 (b : RecWire w ν)
  | partnerCopy (s : Fin S) (b : RecWire w ν)
  | pinBatchAsc (s : Fin S)
  | pinBatchIsHi (s : Fin S)
  | batchGate (s : Fin S) (i : Fin nGBatch)
  | batchOut (s : Fin S) (b : RecWire w ν)
  | sortedCarry (k : Fin ν) (b : RecWire w ν)
  | sortedZero (b : RecWire w ν)
  | pinCheckHasPrev
  | checkGate (i : Fin nGCheck)
  | pinCheckOk
  deriving DecidableEq

def traceFacEquiv (L w ν S nGRam nGBatch nGCheck : ℕ) :
    TraceFac L w ν S nGRam nGBatch nGCheck ≃
      (Unit ⊕ CPUWire L w ⊕ (Fin ν × CPUWire L w) ⊕ Unit ⊕ Fin nGRam ⊕ Unit ⊕ Fin w ⊕ RecWire w ν) ⊕
      ((Fin S × RecWire w ν) ⊕ Fin S ⊕ Fin S ⊕ (Fin S × Fin nGBatch) ⊕ (Fin S × RecWire w ν) ⊕
       (Fin ν × RecWire w ν) ⊕ RecWire w ν ⊕ Unit ⊕ Fin nGCheck ⊕ Unit) where
  toFun
    | .pinConstFalse => Sum.inl (Sum.inl ())
    | .pinCpuInit b => Sum.inl (Sum.inr (Sum.inl b))
    | .cpuCarry k b => Sum.inl (Sum.inr (Sum.inr (Sum.inl (k, b))))
    | .pinAccept => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .ramGate i => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .coinCheck => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    | .readValCheck j => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))
    | .rec0 b => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))))))
    | .partnerCopy s b => Sum.inr (Sum.inl (s, b))
    | .pinBatchAsc s => Sum.inr (Sum.inr (Sum.inl s))
    | .pinBatchIsHi s => Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
    | .batchGate s i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i)))))
    | .batchOut s b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, b))))))
    | .sortedCarry k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b)))))))
    | .sortedZero b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))))
    | .pinCheckHasPrev => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
    | .checkGate i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))
    | .pinCheckOk => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))
  invFun
    | Sum.inl (Sum.inl ()) => .pinConstFalse
    | Sum.inl (Sum.inr (Sum.inl b)) => .pinCpuInit b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (k, b)))) => .cpuCarry k b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .pinAccept
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .ramGate i
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) => .coinCheck
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))) => .readValCheck j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))))) => .rec0 b
    | Sum.inr (Sum.inl (s, b)) => .partnerCopy s b
    | Sum.inr (Sum.inr (Sum.inl s)) => .pinBatchAsc s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => .pinBatchIsHi s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i))))) => .batchGate s i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, b)))))) => .batchOut s b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b))))))) => .sortedCarry k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))) => .sortedZero b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) => .pinCheckHasPrev
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))) => .checkGate i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) => .pinCheckOk
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (u | b | ⟨k, b⟩ | u | i | u | j | b) |
      (⟨s, b⟩ | s | s | ⟨s, i⟩ | ⟨s, b⟩ | ⟨k, b⟩ | b | u | i | u) <;> rfl

instance (L w ν S nGRam nGBatch nGCheck : ℕ) :
    Fintype (TraceFac L w ν S nGRam nGBatch nGCheck) :=
  Fintype.ofEquiv _ (traceFacEquiv L w ν S nGRam nGBatch nGCheck).symm

lemma card_traceFac (L w ν S nGRam nGBatch nGCheck : ℕ) :
    Fintype.card (TraceFac L w ν S nGRam nGBatch nGCheck) =
      1 + (L + 1 + 8 * w + 2) + ν * (L + 1 + 8 * w + 2) + 1 + nGRam + 1 + w + (2 * w + ν + 2) +
      S * (2 * w + ν + 2) + S + S + S * nGBatch + S * (2 * w + ν + 2) +
      ν * (2 * w + ν + 2) + (2 * w + ν + 2) + 1 + nGCheck + 1 := by
  rw [Fintype.card_congr (traceFacEquiv L w ν S nGRam nGBatch nGCheck)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    card_cpuWire, card_recWire]
  ring

section TraceSystem

variable {w ν : ℕ} (prog : RAMProgram) (T R : ℕ)
variable (rc : StandaloneRamCirc prog w) (bc : StandaloneBatchCirc w ν) (cc : StandaloneCheckCirc w ν)

private abbrev TV := TraceVar prog.length w ν (bitonicStages ν).length
  rc.circ.numGates bc.circ.numGates cc.circ.numGates
private abbrev TF := TraceFac prog.length w ν (bitonicStages ν).length
  rc.circ.numGates bc.circ.numGates cc.circ.numGates

private def ramInVar (j : Fin (Fintype.card (RamInWire prog.length w))) : TV prog rc bc cc :=
  match rc.eIn.symm j with
  | .cpu b => .cpu b
  | .coin => .coin
  | .readVal r => .readVal r

private def ramWire (wIdx : ℕ) : TV prog rc bc cc :=
  circWireVar rc.circ (ramInVar prog rc bc cc) .constFalse TraceVar.ramGate wIdx

private def ramRecSrc (b : RecWire w ν) : TV prog rc bc cc :=
  match b with
  | .inact => ramWire prog rc bc cc rc.wMemAct
  | .addr j => ramWire prog rc bc cc (rc.wMemAddr j)
  | .time _ => ramWire prog rc bc cc rc.wMemAct
  | .wr => ramWire prog rc bc cc rc.wMemWr
  | .val j => ramWire prog rc bc cc (rc.wMemVal j)

private def batchInVar (s : Fin (bitonicStages ν).length)
    (j : Fin (Fintype.card (BatchInWire w ν))) : TV prog rc bc cc :=
  match bc.eIn.symm j with
  | .asc => .batchAsc s
  | .isHi => .batchIsHi s
  | .self b => .mrec s.castSucc b
  | .partner b => .partner s b

private def batchWire (s : Fin (bitonicStages ν).length) (wIdx : ℕ) : TV prog rc bc cc :=
  circWireVar bc.circ (batchInVar prog rc bc cc s) .constFalse (TraceVar.batchGate s) wIdx

private def checkInVar (j : Fin (Fintype.card (CheckInWire w ν))) : TV prog rc bc cc :=
  match cc.eIn.symm j with
  | .hasPrev => .checkHasPrev
  | .prev b => .prevSorted b
  | .curr b => .mrec (Fin.last (bitonicStages ν).length) b

private def checkWire (wIdx : ℕ) : TV prog rc bc cc :=
  circWireVar cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate wIdx

private def traceDeg : TF prog rc bc cc → ℕ
  | .pinConstFalse => 1
  | .pinCpuInit _ => 1
  | .cpuCarry _ _ => 2
  | .pinAccept => 2
  | .ramGate _ => 3
  | .coinCheck => 2
  | .readValCheck _ => 2
  | .rec0 _ => 2
  | .partnerCopy _ _ => 2
  | .pinBatchAsc _ => 1
  | .pinBatchIsHi _ => 1
  | .batchGate _ _ => 3
  | .batchOut _ _ => 2
  | .sortedCarry _ _ => 2
  | .sortedZero _ => 1
  | .pinCheckHasPrev => 1
  | .checkGate _ => 3
  | .pinCheckOk => 1

private def traceSys : MaskedSys ν (TV prog rc bc cc) (TF prog rc bc cc) where
  hF := ⟨.pinConstFalse⟩
  deg := traceDeg prog rc bc cc
  deg_le := fun f => by cases f <;> simp [traceDeg]
  portVar := fun f p =>
    match f with
    | .pinConstFalse => .constFalse
    | .pinCpuInit b => .cpu b
    | .cpuCarry _ b => if p.1 = 0 then .cpu b else ramWire prog rc bc cc (rc.wNext b)
    | .pinAccept => if p.1 = 0 then .cpu .halted else .cpu .accepted
    | .ramGate i =>
        if p.1 = 0 then .ramGate i
        else if p.1 = 1 then ramWire prog rc bc cc (rc.circ.in1 i)
        else ramWire prog rc bc cc (rc.circ.in2 i)
    | .coinCheck => if p.1 = 0 then .coin else ramWire prog rc bc cc rc.wCoinUsed
    | .readValCheck j => if p.1 = 0 then .readVal j else ramWire prog rc bc cc rc.wIsLoadMem
    | .rec0 b => if p.1 = 0 then .mrec 0 b else ramRecSrc prog rc bc cc b
    | .partnerCopy s b => if p.1 = 0 then .partner s b else .mrec s.castSucc b
    | .pinBatchAsc s => .batchAsc s
    | .pinBatchIsHi s => .batchIsHi s
    | .batchGate s i =>
        if p.1 = 0 then .batchGate s i
        else if p.1 = 1 then batchWire prog rc bc cc s (bc.circ.in1 i)
        else batchWire prog rc bc cc s (bc.circ.in2 i)
    | .batchOut s b => if p.1 = 0 then .mrec s.succ b else batchWire prog rc bc cc s (bc.wOut b)
    | .sortedCarry _ b => if p.1 = 0 then .prevSorted b else .mrec (Fin.last _) b
    | .sortedZero b => .prevSorted b
    | .pinCheckHasPrev => .checkHasPrev
    | .checkGate i =>
        if p.1 = 0 then .checkGate i
        else if p.1 = 1 then checkWire prog rc bc cc (cc.circ.in1 i)
        else checkWire prog rc bc cc (cc.circ.in2 i)
    | .pinCheckOk => checkWire prog rc bc cc cc.wOk
  portShift := fun f p =>
    match f with
    | .cpuCarry k _ => if p.1 = 0 then (fun _ => false) else carryMask k
    | .partnerCopy s _ => if p.1 = 0 then (fun _ => false) else bitonicMask ((bitonicStages ν)[s.1]'s.2).2
    | .sortedCarry k _ => if p.1 = 0 then (fun _ => false) else carryMask k
    | _ => fun _ => false

private lemma traceSys_shifts (f : TF prog rc bc cc) (p : Fin ((traceSys prog rc bc cc).deg f)) :
    (traceSys prog rc bc cc).portShift f p = (fun _ => false) ∨
    (∃ k : Fin ν, (traceSys prog rc bc cc).portShift f p = carryMask k) ∨
    (∃ q : Fin ν, (traceSys prog rc bc cc).portShift f p = bitonicMask q) := by
  cases f with
  | cpuCarry k _ =>
      dsimp only [traceSys]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
  | partnerCopy s _ =>
      dsimp only [traceSys]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨((bitonicStages ν)[s.1]'s.2).2, rfl⟩)
  | sortedCarry k _ =>
      dsimp only [traceSys]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
  | _ => exact Or.inl rfl

/-- Boolean constraint pattern for each factor `f` at row `x` and local port values `a`. -/
private def traceCondPat (D : ℕ → BitVec w) :
    (f : TF prog rc bc cc) → (Fin ν → Bool) →
    (Fin ((traceSys prog rc bc cc).deg f) → Bool) → Bool
  | .pinConstFalse, _, a => decide (a (0 : Fin 1) = false)
  | .pinCpuInit b, x, a =>
      if bitsToNat x ≤ R ∨ R + T < bitsToNat x then
        decide (a (0 : Fin 1) = cpuBit (cpuInit prog w) b)
      else true
  | .cpuCarry k _, x, a =>
      if R < bitsToNat x ∧ bitsToNat x ≤ R + T ∧ lowestOne x = some k then
        decide (a (0 : Fin 2) = a (1 : Fin 2))
      else true
  | .pinAccept, x, a =>
      if bitsToNat x = R + T then a (0 : Fin 2) && a (1 : Fin 2) else true
  | .ramGate i, _, a =>
      decide (a (0 : Fin 3) = rc.circ.fn i (a (1 : Fin 3)) (a (2 : Fin 3)))
  | .coinCheck, x, a =>
      if R ≤ bitsToNat x ∧ bitsToNat x < R + T then (a (1 : Fin 2) || !a (0 : Fin 2)) else decide (a (0 : Fin 2) = false)
  | .readValCheck _, x, a =>
      if R ≤ bitsToNat x ∧ bitsToNat x < R + T then (a (1 : Fin 2) || !a (0 : Fin 2)) else decide (a (0 : Fin 2) = false)
  | .rec0 b, x, a =>
      let idx := bitsToNat x
      if idx < R then
        match b with
        | .inact => decide (a (0 : Fin 2) = false)
        | .addr j => decide (a (0 : Fin 2) = idx.testBit j.1)
        | .time _ => decide (a (0 : Fin 2) = false)
        | .wr => decide (a (0 : Fin 2) = true)
        | .val j => decide (a (0 : Fin 2) = (D idx).getLsbD j.1)
      else if idx < R + T then
        match b with
        | .inact => decide (a (0 : Fin 2) = !(a (1 : Fin 2)))
        | .addr _ => decide (a (0 : Fin 2) = a (1 : Fin 2))
        | .time j => decide (a (0 : Fin 2) = (a (1 : Fin 2) && (idx - R + 1).testBit j.1))
        | .wr => decide (a (0 : Fin 2) = a (1 : Fin 2))
        | .val _ => decide (a (0 : Fin 2) = a (1 : Fin 2))
      else
        match b with
        | .inact => decide (a (0 : Fin 2) = true)
        | _ => decide (a (0 : Fin 2) = false)
  | .partnerCopy _ _, _, a => decide (a (0 : Fin 2) = a (1 : Fin 2))
  | .pinBatchAsc s, x, a => decide (a (0 : Fin 1) = bitonicAsc ν ((bitonicStages ν)[s.1]'s.2).1 x)
  | .pinBatchIsHi s, x, a => decide (a (0 : Fin 1) = x ((bitonicStages ν)[s.1]'s.2).2)
  | .batchGate _ i, _, a => decide (a (0 : Fin 3) = bc.circ.fn i (a (1 : Fin 3)) (a (2 : Fin 3)))
  | .batchOut _ _, _, a => decide (a (0 : Fin 2) = a (1 : Fin 2))
  | .sortedCarry k _, x, a =>
      if lowestOne x = some k then decide (a (0 : Fin 2) = a (1 : Fin 2)) else true
  | .sortedZero _, x, a =>
      if lowestOne x = none then decide (a (0 : Fin 1) = false) else true
  | .pinCheckHasPrev, x, a => decide (a (0 : Fin 1) = (lowestOne x).isSome)
  | .checkGate i, _, a => decide (a (0 : Fin 3) = cc.circ.fn i (a (1 : Fin 3)) (a (2 : Fin 3)))
  | .pinCheckOk, _, a => a (0 : Fin 1)

private def traceTab {K : Type} [Field K] (D : ℕ → BitVec w) (f : TF prog rc bc cc)
    (x : Fin ν → Bool) (a : Fin ((traceSys prog rc bc cc).deg f) → Bool) : K :=
  if traceCondPat prog T R rc bc cc D f x a then 1 else 0

private lemma traceTab_01 {K : Type} [Field K] (D : ℕ → BitVec w) (f : TF prog rc bc cc)
    (x : Fin ν → Bool) (a : Fin ((traceSys prog rc bc cc).deg f) → Bool) :
    traceTab prog T R rc bc cc (K := K) D f x a = 0 ∨
    traceTab prog T R rc bc cc (K := K) D f x a = 1 := by
  unfold traceTab; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma traceTab_indep_ge {K : Type} [Field K] (D₁ D₂ : ℕ → BitVec w)
    (f : TF prog rc bc cc) (x : Fin ν → Bool) (hx : R ≤ bitsToNat x) :
    traceTab prog T R rc bc cc (K := K) D₁ f x =
    traceTab prog T R rc bc cc (K := K) D₂ f x := by
  cases f with
  | rec0 b =>
      funext a; unfold traceTab traceCondPat
      dsimp only
      have hnot : ¬ (bitsToNat x < R) := Nat.not_lt.mpr hx
      simp [hnot]
  | _ => rfl

private lemma traceTab_dep_lt {K : Type} [Field K] (D₁ D₂ : ℕ → BitVec w)
    (f : TF prog rc bc cc) (x : Fin ν → Bool) (hx : bitsToNat x < R)
    (hD : D₁ (bitsToNat x) = D₂ (bitsToNat x)) :
    traceTab prog T R rc bc cc (K := K) D₁ f x =
    traceTab prog T R rc bc cc (K := K) D₂ f x := by
  cases f with
  | rec0 b =>
      funext a; unfold traceTab traceCondPat
      cases b <;> simp [hx, hD]
  | _ => rfl

/-- Helper: product of `{0,1}` indicators over a finite index type. -/
private lemma prod_ite_one_zero {ι : Type} [Fintype ι] {K : Type} [Field K] (P : ι → Bool) :
    (∏ i : ι, if P i = true then (1 : K) else 0) =
      if ∀ i : ι, P i = true then (1 : K) else 0 := by
  classical
  by_cases h : ∀ i : ι, P i = true
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private def traceValid (D : ℕ → BitVec w) (y : TV prog rc bc cc → (Fin ν → Bool) → Bool) : Prop :=
  ∀ (f : TF prog rc bc cc) (x : Fin ν → Bool),
    traceCondPat prog T R rc bc cc D f x
      (fun p => y ((traceSys prog rc bc cc).portVar f p)
                  (fun k => xor (x k) ((traceSys prog rc bc cc).portShift f p k))) = true

private lemma traceSys_term_eq {K : Type} [Field K] (D : ℕ → BitVec w)
    (y : TV prog rc bc cc → (Fin ν → Bool) → Bool) :
    (∏ f : TF prog rc bc cc, ∏ x : Fin ν → Bool,
      traceTab prog T R rc bc cc (K := K) D f x
        (fun p => y ((traceSys prog rc bc cc).portVar f p)
                    (fun k => xor (x k) ((traceSys prog rc bc cc).portShift f p k)))) =
    @ite K (traceValid prog T R rc bc cc D y) (Classical.propDecidable _) 1 0 := by
  classical
  unfold traceTab
  have h1 : ∀ f : TF prog rc bc cc,
      (∏ x : Fin ν → Bool,
        if traceCondPat prog T R rc bc cc D f x
            (fun p => y ((traceSys prog rc bc cc).portVar f p)
                        (fun k => xor (x k) ((traceSys prog rc bc cc).portShift f p k))) = true
        then (1 : K) else 0) =
      if ∀ x : Fin ν → Bool,
        traceCondPat prog T R rc bc cc D f x
          (fun p => y ((traceSys prog rc bc cc).portVar f p)
                      (fun k => xor (x k) ((traceSys prog rc bc cc).portShift f p k))) = true
      then (1 : K) else 0 := fun f => prod_ite_one_zero _
  simp_rw [h1]
  by_cases hv : traceValid prog T R rc bc cc D y
  · rw [if_pos hv]
    exact Finset.prod_eq_one fun f _ => if_pos (hv f)
  · rw [if_neg hv]
    unfold traceValid at hv
    push Not at hv
    rcases hv with ⟨f, x, hfx⟩
    exact Finset.prod_eq_zero (Finset.mem_univ f) (if_neg fun hf => hfx (hf x))

/-- Extract the coin sequence `Fin T → Bool` from an assignment `y`. -/
private def extractCoins (y : TV prog rc bc cc → (Fin ν → Bool) → Bool) : Fin T → Bool :=
  fun t => y .coin (natToBits ν (R + t.1))

/-- Canonical RAM state at step `t ≤ T` for coin sequence `coins : Fin T → Bool`. -/
private def canonRamRun (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
    RAMState w × Bool :=
  ramRun prog D t (fun i => coins ⟨i.1, by omega⟩)

private lemma canonRamRun_zero (D : ℕ → BitVec w) (coins : Fin T → Bool) :
    canonRamRun prog T D coins 0 (Nat.zero_le T) = (RAMState.init w D, true) := rfl

private lemma canonRamRun_succ (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : ℕ) (ht : t + 1 ≤ T) :
    canonRamRun prog T D coins (t + 1) ht =
      let (st, ok) := canonRamRun prog T D coins t (Nat.le_of_succ_le ht)
      let c := coins ⟨t, ht⟩
      let (st', used) := ramStep prog st c
      (st', ok && (used || !c)) := rfl

private lemma canonRamRun_full (D : ℕ → BitVec w) (coins : Fin T → Bool) :
    canonRamRun prog T D coins T le_rfl = ramRun prog D T coins := rfl

private lemma canonRamRun_congr (D : ℕ → BitVec w) (coins : Fin T → Bool)
    {t₁ t₂ : ℕ} (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) (heq : t₁ = t₂) :
    canonRamRun prog T D coins t₁ h₁ = canonRamRun prog T D coins t₂ h₂ := by
  subst heq; rfl

private lemma canonRamRun_ok_iff (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
    (canonRamRun prog T D coins t ht).2 = true ↔
      ∀ (s : Fin T) (_hs : s.1 < t),
        ((ramStep prog (canonRamRun prog T D coins s.1 (le_of_lt s.2)).1 (coins s)).2 || !coins s) = true := by
  induction t with
  | zero => simp [canonRamRun_zero]
  | succ t ih =>
      rw [canonRamRun_succ]
      dsimp only
      rw [Bool.and_eq_true, ih (Nat.le_of_succ_le ht)]
      constructor
      · rintro ⟨hprev, hlast⟩ s hs
        by_cases hlt : s.1 < t
        · exact hprev s hlt
        · have heq : s = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hlast
      · intro hall
        exact ⟨fun s hs => hall s (Nat.lt_succ_of_lt hs), hall ⟨t, ht⟩ (Nat.lt_succ_self t)⟩

/-- Canonical read value fed to step `t : Fin T` along `coins`. -/
private def canonStepRead (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : Fin T) : BitVec w :=
  let st := (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1
  if (cpuStep prog (cpuOfRAM prog st) (coins t) 0).isLoadMem then
    st.mem (cpuValA prog (cpuOfRAM prog st)).toNat
  else 0

private def canonStepRes (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : Fin T) : CPUStepRes prog w :=
  let st := (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1
  cpuStep prog (cpuOfRAM prog st) (coins t) (canonStepRead prog T D coins t)

private lemma canonStepRes_bridge (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : Fin T) :
    let st := (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1
    let res := canonStepRes prog T D coins t
    res.next = cpuOfRAM prog (ramStep prog st (coins t)).1 ∧
    res.coinUsed = (ramStep prog st (coins t)).2 ∧
    (ramStep prog st (coins t)).1.mem =
      if res.memAct && res.memWr then
        Function.update st.mem res.memAddr.toNat res.memVal
      else st.mem := by
  apply cpuStep_eq_ramStep
  intro hlm
  unfold canonStepRead
  dsimp only
  rw [← cpuStep_isLoadMem_indep prog _ (coins t) (canonStepRead prog T D coins t) 0]
  rw [hlm, if_pos rfl]

private lemma canonStepRes_seqMem (D : ℕ → BitVec w) (coins : Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
    seqMem D (fun s => (canonStepRes prog T D coins s).memAct)
      (fun s => (canonStepRes prog T D coins s).memWr)
      (fun s => (canonStepRes prog T D coins s).memAddr)
      (fun s => (canonStepRes prog T D coins s).memVal) t ht =
    (canonRamRun prog T D coins t ht).1.mem := by
  induction t with
  | zero => rfl
  | succ t ih =>
      conv_lhs => unfold seqMem
      rw [canonRamRun_succ]
      dsimp only
      rw [ih (Nat.le_of_succ_le ht), (canonStepRes_bridge prog T D coins ⟨t, ht⟩).2.2]

/-- Canonical `CPUState` at row `x` for `coins`. -/
private def canonCPU (D : ℕ → BitVec w) (coins : Fin T → Bool) (x : Fin ν → Bool) : CPUState prog w :=
  if h : R ≤ bitsToNat x ∧ bitsToNat x ≤ R + T then
    cpuOfRAM prog (canonRamRun prog T D coins (bitsToNat x - R) (by omega)).1
  else cpuInit prog w

private def canonCoin (coins : Fin T → Bool) (x : Fin ν → Bool) : Bool :=
  if h : R ≤ bitsToNat x ∧ bitsToNat x < R + T then
    coins ⟨bitsToNat x - R, by omega⟩
  else false

private def canonRead (D : ℕ → BitVec w) (coins : Fin T → Bool) (x : Fin ν → Bool) : BitVec w :=
  if h : R ≤ bitsToNat x ∧ bitsToNat x < R + T then
    canonStepRead prog T D coins ⟨bitsToNat x - R, by omega⟩
  else 0

private def canonRamIn (D : ℕ → BitVec w) (coins : Fin T → Bool) (x : Fin ν → Bool)
    (j : Fin (Fintype.card (RamInWire prog.length w))) : Bool :=
  match rc.eIn.symm j with
  | .cpu b => cpuBit (canonCPU prog T R D coins x) b
  | .coin => canonCoin T R coins x
  | .readVal r => (canonRead prog T R D coins x).getLsbD r.1

private def canonRec0 (D : ℕ → BitVec w) (coins : Fin T → Bool) : (Fin ν → Bool) → MemRec w ν :=
  traceRec0 R D
    (fun t => (canonStepRes prog T D coins t).memAct)
    (fun t => (canonStepRes prog T D coins t).memWr)
    (fun t => (canonStepRes prog T D coins t).memAddr)
    (fun t => (canonStepRes prog T D coins t).memVal)

private def canonRec (D : ℕ → BitVec w) (coins : Fin T → Bool)
    (s : Fin ((bitonicStages ν).length + 1)) : (Fin ν → Bool) → MemRec w ν :=
  bitonicRun recKey ((bitonicStages ν).take s.1) (canonRec0 prog T R D coins)

private def canonPartner (D : ℕ → BitVec w) (coins : Fin T → Bool)
    (s : Fin (bitonicStages ν).length) (x : Fin ν → Bool) : MemRec w ν :=
  canonRec prog T R D coins s.castSucc
    (fun j => xor (x j) (bitonicMask ((bitonicStages ν)[s.1]'s.2).2 j))

private def canonBatchIn (D : ℕ → BitVec w) (coins : Fin T → Bool)
    (s : Fin (bitonicStages ν).length) (x : Fin ν → Bool)
    (j : Fin (Fintype.card (BatchInWire w ν))) : Bool :=
  match bc.eIn.symm j with
  | .asc => bitonicAsc ν ((bitonicStages ν)[s.1]'s.2).1 x
  | .isHi => x ((bitonicStages ν)[s.1]'s.2).2
  | .self b => recBit (canonRec prog T R D coins s.castSucc x) b
  | .partner b => recBit (canonPartner prog T R D coins s x) b

private def canonPrevSorted (D : ℕ → BitVec w) (coins : Fin T → Bool) (x : Fin ν → Bool) : MemRec w ν :=
  match lowestOne x with
  | none => { inact := false, addr := 0, time := fun _ => false, wr := false, val := 0 }
  | some k => canonRec prog T R D coins (Fin.last _) (fun j => xor (x j) (carryMask k j))

private def canonCheckIn (D : ℕ → BitVec w) (coins : Fin T → Bool) (x : Fin ν → Bool)
    (j : Fin (Fintype.card (CheckInWire w ν))) : Bool :=
  match cc.eIn.symm j with
  | .hasPrev => (lowestOne x).isSome
  | .prev b => recBit (canonPrevSorted prog T R D coins x) b
  | .curr b => recBit (canonRec prog T R D coins (Fin.last _) x) b

/-- Full canonical assignment of all `TraceVar` variables determined by `coins : Fin T → Bool`. -/
private def canonAssign (D : ℕ → BitVec w) (coins : Fin T → Bool) :
    TV prog rc bc cc → (Fin ν → Bool) → Bool
  | .constFalse, _ => false
  | .cpu b, x => cpuBit (canonCPU prog T R D coins x) b
  | .coin, x => canonCoin T R coins x
  | .readVal j, x => (canonRead prog T R D coins x).getLsbD j.1
  | .ramGate i, x => rc.circ.eval (canonRamIn prog T R rc D coins x) ⟨Fintype.card (RamInWire prog.length w) + 1 + i.1, by omega⟩
  | .mrec s b, x => recBit (canonRec prog T R D coins s x) b
  | .partner s b, x => recBit (canonPartner prog T R D coins s x) b
  | .batchAsc s, x => bitonicAsc ν ((bitonicStages ν)[s.1]'s.2).1 x
  | .batchIsHi s, x => x ((bitonicStages ν)[s.1]'s.2).2
  | .batchGate s i, x => bc.circ.eval (canonBatchIn prog T R bc D coins s x) ⟨Fintype.card (BatchInWire w ν) + 1 + i.1, by omega⟩
  | .prevSorted b, x => recBit (canonPrevSorted prog T R D coins x) b
  | .checkHasPrev, x => (lowestOne x).isSome
  | .checkGate i, x => cc.circ.eval (canonCheckIn prog T R cc D coins x) ⟨Fintype.card (CheckInWire w ν) + 1 + i.1, by omega⟩

private lemma ramInState_of_cpuBit (s : CPUState prog w) (coin : Bool) (rv : BitVec w)
    (inp : Fin (Fintype.card (RamInWire prog.length w)) → Bool)
    (hcpu : ∀ b, inp (rc.eIn (.cpu b)) = cpuBit s b)
    (hcoin : inp (rc.eIn .coin) = coin)
    (hrv : ∀ j, inp (rc.eIn (.readVal j)) = rv.getLsbD j.1) :
    ramInState prog w rc.eIn inp = s ∧ inp (rc.eIn .coin) = coin ∧ ramInReadVal prog w rc.eIn inp = rv := by
  refine ⟨?_, hcoin, ?_⟩
  · cases s with
    | mk pc regs halted accepted =>
        unfold ramInState
        congr 1
        · have hfn : (fun k => inp (rc.eIn (.cpu (.pc k)))) = fun k => decide (k = pc) :=
            funext fun k => hcpu (.pc k)
          rw [hfn, decodePc_oneHot]
        · funext r
          have hfn : (fun j : Fin w => inp (rc.eIn (.cpu (.reg r j)))) = fun j => (regs r).getLsbD j.1 :=
            funext fun j => hcpu (.reg r j)
          rw [hfn, bitsToNat_bitVec_getLsbD]
          exact BitVec.eq_of_toNat_eq (by simp)
        · exact hcpu .halted
        · exact hcpu .accepted
  · unfold ramInReadVal
    have hfn : (fun j : Fin w => inp (rc.eIn (.readVal j))) = fun j => rv.getLsbD j.1 :=
      funext hrv
    rw [hfn, bitsToNat_bitVec_getLsbD]
    exact BitVec.eq_of_toNat_eq (by simp)

private lemma extractCoins_canonAssign (hRTν : R + T ≤ 2 ^ ν) (D : ℕ → BitVec w) (coins : Fin T → Bool) :
    extractCoins prog T R rc bc cc (canonAssign prog T R rc bc cc D coins) = coins := by
  funext t
  dsimp only [extractCoins, canonAssign, canonCoin]
  have hval : bitsToNat (natToBits ν (R + t.1)) = R + t.1 := bitsToNat_natToBits (by omega)
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma bitonicRun_take_succ {α : Type} (key : α → ℕ)
    (l : List (Fin ν × Fin ν)) (s : Fin l.length) (f : (Fin ν → Bool) → α) :
    bitonicRun key (l.take (s.1 + 1)) f =
      bitonicStep key (l[s.1]'s.2) (bitonicRun key (l.take s.1) f) := by
  rw [List.take_succ_eq_append_getElem s.2, bitonicRun_append]
  rfl

/-- **Half A (Completeness):** Every accepting coin sequence produces a valid assignment `canonAssign D coins`. -/
private lemma canonAssign_valid (hRw : R ≤ 2 ^ w) (hRTν : R + T < 2 ^ ν) (hTν : T < 2 ^ ν)
    (D : ℕ → BitVec w) (hDsupp : ∀ a, R ≤ a → D a = 0)
    (coins : Fin T → Bool) (hacc : ramAccepts prog T D coins = true) :
    traceValid prog T R rc bc cc D (canonAssign prog T R rc bc cc D coins) := by
  set y := canonAssign prog T R rc bc cc D coins
  have hacc' : (canonRamRun prog T D coins T le_rfl).2 = true ∧
      (canonRamRun prog T D coins T le_rfl).1.halted = true ∧
      (canonRamRun prog T D coins T le_rfl).1.accepted = true := by
    unfold ramAccepts at hacc
    rw [← canonRamRun_full prog T D coins] at hacc
    simpa [Bool.and_eq_true, and_assoc] using hacc
  -- Helper: evaluate `ramWire`, `batchWire`, `checkWire` on `y`
  have hramIn_eq : ∀ x, (fun j => y (ramInVar prog rc bc cc j) x) = canonRamIn prog T R rc D coins x := by
    intro x; funext j; unfold ramInVar canonRamIn; cases rc.eIn.symm j <;> rfl
  have hramW : ∀ x wIdx (hw : wIdx < Fintype.card (RamInWire prog.length w) + 1 + rc.circ.numGates),
      y (ramWire prog rc bc cc wIdx) x = rc.circ.evalNat (canonRamIn prog T R rc D coins x) wIdx := by
    intro x wIdx hw
    rw [← hramIn_eq x]
    exact circWireVar_evalNat rc.circ (ramInVar prog rc bc cc) .constFalse TraceVar.ramGate (fun v => y v x) rfl
      (fun i => by rw [hramIn_eq x]; rfl) wIdx hw
  have hramSt : ∀ (x : Fin ν → Bool),
      ramInState prog w rc.eIn (canonRamIn prog T R rc D coins x) = canonCPU prog T R D coins x ∧
      canonRamIn prog T R rc D coins x (rc.eIn .coin) = canonCoin T R coins x ∧
      ramInReadVal prog w rc.eIn (canonRamIn prog T R rc D coins x) = canonRead prog T R D coins x := by
    intro x
    apply ramInState_of_cpuBit prog rc
    · intro b; unfold canonRamIn; rw [Equiv.symm_apply_apply]
    · unfold canonRamIn; rw [Equiv.symm_apply_apply]
    · intro j; unfold canonRamIn; rw [Equiv.symm_apply_apply]
  have hbatchIn_eq : ∀ s x, (fun j => y (batchInVar prog rc bc cc s j) x) = canonBatchIn prog T R bc D coins s x := by
    intro s x; funext j; unfold batchInVar canonBatchIn; cases bc.eIn.symm j <;> rfl
  have hbatchW : ∀ s x wIdx (hw : wIdx < Fintype.card (BatchInWire w ν) + 1 + bc.circ.numGates),
      y (batchWire prog rc bc cc s wIdx) x = bc.circ.evalNat (canonBatchIn prog T R bc D coins s x) wIdx := by
    intro s x wIdx hw
    rw [← hbatchIn_eq s x]
    exact circWireVar_evalNat bc.circ (batchInVar prog rc bc cc s) .constFalse (TraceVar.batchGate s) (fun v => y v x) rfl
      (fun i => by rw [hbatchIn_eq s x]; rfl) wIdx hw
  have hcheckIn_eq : ∀ x, (fun j => y (checkInVar prog rc bc cc j) x) = canonCheckIn prog T R cc D coins x := by
    intro x; funext j; unfold checkInVar canonCheckIn; cases cc.eIn.symm j <;> rfl
  have hcheckW : ∀ x wIdx (hw : wIdx < Fintype.card (CheckInWire w ν) + 1 + cc.circ.numGates),
      y (checkWire prog rc bc cc wIdx) x = cc.circ.evalNat (canonCheckIn prog T R cc D coins x) wIdx := by
    intro x wIdx hw
    rw [← hcheckIn_eq x]
    exact circWireVar_evalNat cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate (fun v => y v x) rfl
      (fun i => by rw [hcheckIn_eq x]; rfl) wIdx hw
  have hxor0 : ∀ x : Fin ν → Bool, (fun k => xor (x k) false) = x := fun x => by
    funext k; cases x k <;> rfl
  intro f x
  cases f with
  | pinConstFalse => simp [traceCondPat, traceSys, y, canonAssign]
  | pinCpuInit b =>
      simp only [traceCondPat, traceSys, hxor0, y, canonAssign]
      split_ifs with h
      · rw [decide_eq_true_eq]
        unfold canonCPU
        split_ifs with h2
        · have heq : bitsToNat x - R = 0 := by omega
          have h0 : canonRamRun prog T D coins (bitsToNat x - R) (by omega) = (RAMState.init w D, true) :=
            (canonRamRun_congr prog T D coins (by omega) (Nat.zero_le T) heq).trans
              (canonRamRun_zero prog T D coins)
          rw [h0, cpuOfRAM_init]
        · rfl
      · rfl
  | cpuCarry k b =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero]
      split_ifs with h
      · rcases h with ⟨hRlt, hleRT, hlow⟩
        rw [decide_eq_true_eq]
        set xPrev : Fin ν → Bool := fun j => xor (x j) (carryMask k j)
        have hprevVal : bitsToNat xPrev + 1 = bitsToNat x := lowestOne_carry_add_one x k hlow
        rw [hramW xPrev (rc.wNext b) (rc.hwNext b), rc.heNext, (hramSt xPrev).1, (hramSt xPrev).2.1, (hramSt xPrev).2.2]
        let t : Fin T := ⟨bitsToNat xPrev - R, by omega⟩
        have hcpuP : canonCPU prog T R D coins xPrev = cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1 := by
          unfold canonCPU; rw [dif_pos ⟨by omega, by omega⟩]
        have hcoinP : canonCoin T R coins xPrev = coins t := by
          unfold canonCoin; rw [dif_pos ⟨by omega, by omega⟩]
        have hreadP : canonRead prog T R D coins xPrev = canonStepRead prog T D coins t := by
          unfold canonRead; rw [dif_pos ⟨by omega, by omega⟩]
        rw [hcpuP, hcoinP, hreadP]
        have hbr := (canonStepRes_bridge prog T D coins t).1
        have hcpuX : canonCPU prog T R D coins x = cpuOfRAM prog (canonRamRun prog T D coins (t.1 + 1) t.2).1 := by
          unfold canonCPU; rw [dif_pos ⟨by omega, hleRT⟩]
          congr 2
          exact canonRamRun_congr prog T D coins _ t.2 (by dsimp [t]; omega)
        change cpuBit (canonCPU prog T R D coins x) b = cpuBit (canonStepRes prog T D coins t).next b
        rw [hcpuX, hbr, canonRamRun_succ]
      · rfl
  | pinAccept =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero]
      split_ifs with h
      · change ((canonCPU prog T R D coins x).halted && (canonCPU prog T R D coins x).accepted) = true
        have hcpuX : canonCPU prog T R D coins x = cpuOfRAM prog (canonRamRun prog T D coins T le_rfl).1 := by
          unfold canonCPU; rw [dif_pos ⟨by omega, by omega⟩]
          congr 2
          exact canonRamRun_congr prog T D coins _ le_rfl (by omega)
        rw [hcpuX]
        simp [cpuOfRAM, hacc'.2.1, hacc'.2.2]
      · rfl
  | ramGate i =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
        Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, decide_eq_true_eq]
      exact (circWireVar_prod_iff rc.circ (ramInVar prog rc bc cc) .constFalse TraceVar.ramGate
        (fun v => y v x) rfl).mpr (fun j => by rw [hramIn_eq x]; rfl) i
  | coinCheck =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero]
      split_ifs with h
      · rw [hramW x rc.wCoinUsed rc.hwCoinUsed, rc.heCoinUsed, (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2]
        let t : Fin T := ⟨bitsToNat x - R, by omega⟩
        have hcpuX : canonCPU prog T R D coins x = cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1 := by
          unfold canonCPU; rw [dif_pos ⟨h.1, le_of_lt h.2⟩]
        have hcoinX : canonCoin T R coins x = coins t := by unfold canonCoin; rw [dif_pos h]
        have hreadX : canonRead prog T R D coins x = canonStepRead prog T D coins t := by unfold canonRead; rw [dif_pos h]
        change ((cpuStep prog (canonCPU prog T R D coins x) (canonCoin T R coins x) (canonRead prog T R D coins x)).coinUsed ||
          !(canonCoin T R coins x)) = true
        rw [hcpuX, hcoinX, hreadX]
        change ((canonStepRes prog T D coins t).coinUsed || !coins t) = true
        rw [(canonStepRes_bridge prog T D coins t).2.1]
        exact (canonRamRun_ok_iff prog T D coins T le_rfl).mp hacc'.1 t t.2
      · change decide (canonCoin T R coins x = false) = true
        unfold canonCoin; rw [dif_neg h]; rfl
  | readValCheck j =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero]
      split_ifs with h
      · rw [hramW x rc.wIsLoadMem rc.hwIsLoadMem, rc.heIsLoadMem, (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2]
        let t : Fin T := ⟨bitsToNat x - R, by omega⟩
        have hcpuX : canonCPU prog T R D coins x = cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1 := by
          unfold canonCPU; rw [dif_pos ⟨h.1, le_of_lt h.2⟩]
        have hcoinX : canonCoin T R coins x = coins t := by unfold canonCoin; rw [dif_pos h]
        have hreadX : canonRead prog T R D coins x = canonStepRead prog T D coins t := by unfold canonRead; rw [dif_pos h]
        change ((cpuStep prog (canonCPU prog T R D coins x) (canonCoin T R coins x) (canonRead prog T R D coins x)).isLoadMem ||
          !((canonRead prog T R D coins x).getLsbD j.1)) = true
        rw [hcpuX, hcoinX, hreadX]
        cases hlm : (cpuStep prog (cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1) (coins t) 0).isLoadMem
        · unfold canonStepRead; dsimp only; rw [hlm]; simp
        · rw [cpuStep_isLoadMem_indep prog _ (coins t) _ 0, hlm]; rfl
      · change decide ((canonRead prog T R D coins x).getLsbD j.1 = false) = true
        unfold canonRead; rw [dif_neg h]; simp
  | rec0 b =>
      simp only [traceCondPat, traceSys, hxor0]
      have hrec0_b : y (.mrec 0 b) x = recBit (canonRec0 prog T R D coins x) b := rfl
      by_cases hxR : bitsToNat x < R
      · rw [if_pos hxR]
        have htr : canonRec0 prog T R D coins x =
            { inact := false, addr := BitVec.ofNat w (bitsToNat x), time := fun _ => false,
              wr := true, val := D (bitsToNat x) } := by
          unfold canonRec0 traceRec0 traceRec0At; rw [dif_pos hxR]
        cases b with
        | inact =>
            simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
            rw [hrec0_b, htr]; rfl
        | addr j =>
            simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
            rw [hrec0_b, htr]
            simp only [recBit, BitVec.getLsbD_ofNat, decide_eq_true j.2, Bool.true_and]
        | time j =>
            simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
            rw [hrec0_b, htr]; rfl
        | wr =>
            simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
            rw [hrec0_b, htr]; rfl
        | val j =>
            simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
            rw [hrec0_b, htr]; rfl
      · rw [if_neg hxR]
        by_cases hxRT : bitsToNat x < R + T
        · rw [if_pos hxRT]
          let t : Fin T := ⟨bitsToNat x - R, by omega⟩
          have hcpuX : canonCPU prog T R D coins x = cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1 := by
            unfold canonCPU; rw [dif_pos ⟨by omega, le_of_lt hxRT⟩]
          have hcoinX : canonCoin T R coins x = coins t := by unfold canonCoin; rw [dif_pos ⟨by omega, hxRT⟩]
          have hreadX : canonRead prog T R D coins x = canonStepRead prog T D coins t := by
            unfold canonRead; rw [dif_pos ⟨by omega, hxRT⟩]
          have hstepE : cpuStep prog (canonCPU prog T R D coins x) (canonCoin T R coins x) (canonRead prog T R D coins x) =
              canonStepRes prog T D coins t := by
            rw [hcpuX, hcoinX, hreadX]; rfl
          have htr : canonRec0 prog T R D coins x =
              if (canonStepRes prog T D coins t).memAct then
                { inact := false, addr := (canonStepRes prog T D coins t).memAddr,
                  time := natToBits ν (t.1 + 1), wr := (canonStepRes prog T D coins t).memWr,
                  val := (canonStepRes prog T D coins t).memVal }
              else { inact := true, addr := 0, time := fun _ => false, wr := false, val := 0 } := by
            unfold canonRec0 traceRec0 traceRec0At; rw [dif_neg hxR, dif_pos hxRT]
          cases b with
          | inact =>
              simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
                hramW x rc.wMemAct rc.hwMemAct, rc.heMemAct,
                (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2, hstepE, decide_eq_true_eq]
              rw [hrec0_b, htr]; cases (canonStepRes prog T D coins t).memAct <;> rfl
          | addr j =>
              simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
                hramW x (rc.wMemAddr j) (rc.hwMemAddr j), rc.heMemAddr,
                (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2, hstepE, decide_eq_true_eq]
              rw [hrec0_b, htr]; cases hact : (canonStepRes prog T D coins t).memAct
              · dsimp only [canonStepRes]
                simp [(cpuStep_not_memAct prog _ _ _ hact).1, recBit]
              · rfl
          | time j =>
              simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
                hramW x rc.wMemAct rc.hwMemAct, rc.heMemAct,
                (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2, hstepE, decide_eq_true_eq]
              rw [hrec0_b, htr]; cases (canonStepRes prog T D coins t).memAct <;> rfl
          | wr =>
              simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
                hramW x rc.wMemWr rc.hwMemWr, rc.heMemWr,
                (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2, hstepE, decide_eq_true_eq]
              rw [hrec0_b, htr]; cases hact : (canonStepRes prog T D coins t).memAct
              · dsimp only [canonStepRes]
                simp [(cpuStep_not_memAct prog _ _ _ hact).2.1, recBit]
              · rfl
          | val j =>
              simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
                hramW x (rc.wMemVal j) (rc.hwMemVal j), rc.heMemVal,
                (hramSt x).1, (hramSt x).2.1, (hramSt x).2.2, hstepE, decide_eq_true_eq]
              rw [hrec0_b, htr]; cases hact : (canonStepRes prog T D coins t).memAct
              · dsimp only [canonStepRes]
                simp [(cpuStep_not_memAct prog _ _ _ hact).2.2, recBit]
              · rfl
        · rw [if_neg hxRT]
          have htr : canonRec0 prog T R D coins x =
              { inact := true, addr := 0, time := fun _ => false, wr := false, val := 0 } := by
            unfold canonRec0 traceRec0 traceRec0At; rw [dif_neg hxR, dif_neg hxRT]
          cases b <;> (simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]; rw [hrec0_b, htr]; simp [recBit])
  | partnerCopy s b =>
      simp [traceCondPat, traceSys, y, canonAssign, canonPartner]
  | pinBatchAsc s =>
      simp [traceCondPat, traceSys, y, canonAssign]
  | pinBatchIsHi s =>
      simp [traceCondPat, traceSys, y, canonAssign]
  | batchGate s i =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
        Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, decide_eq_true_eq]
      exact (circWireVar_prod_iff bc.circ (batchInVar prog rc bc cc s) .constFalse (TraceVar.batchGate s)
        (fun v => y v x) rfl).mpr (fun j => by rw [hbatchIn_eq s x]; rfl) i
  | batchOut s b =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
        decide_eq_true_eq]
      rw [hbatchW s x (bc.wOut b) (bc.hwOut b), bc.heOut]
      have hInA : canonBatchIn prog T R bc D coins s x (bc.eIn .asc) =
          bitonicAsc ν ((bitonicStages ν)[s.1]'s.2).1 x := by unfold canonBatchIn; rw [Equiv.symm_apply_apply]
      have hInH : canonBatchIn prog T R bc D coins s x (bc.eIn .isHi) =
          x ((bitonicStages ν)[s.1]'s.2).2 := by unfold canonBatchIn; rw [Equiv.symm_apply_apply]
      have hInS : recOfBits (fun k => canonBatchIn prog T R bc D coins s x (bc.eIn (.self k))) =
          canonRec prog T R D coins s.castSucc x := by
        have hfn : (fun k => canonBatchIn prog T R bc D coins s x (bc.eIn (.self k))) =
            recBit (canonRec prog T R D coins s.castSucc x) :=
          funext fun k => by unfold canonBatchIn; rw [Equiv.symm_apply_apply]
        rw [hfn, recOfBits_recBit]
      have hInP : recOfBits (fun k => canonBatchIn prog T R bc D coins s x (bc.eIn (.partner k))) =
          canonPartner prog T R D coins s x := by
        have hfn : (fun k => canonBatchIn prog T R bc D coins s x (bc.eIn (.partner k))) =
            recBit (canonPartner prog T R D coins s x) :=
          funext fun k => by unfold canonBatchIn; rw [Equiv.symm_apply_apply]
        rw [hfn, recOfBits_recBit]
      rw [hInA, hInH, hInS, hInP, canonPartner, bitonicCmp_eq_step]
      change recBit (canonRec prog T R D coins s.succ x) b = _
      unfold canonRec
      rw [Fin.val_succ, bitonicRun_take_succ]
      rfl
  | sortedCarry k b =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero]
      split_ifs with h
      · simp [y, canonAssign, canonPrevSorted, h]
      · rfl
  | sortedZero b =>
      simp only [traceCondPat, traceSys, hxor0]
      split_ifs with h
      · simp [y, canonAssign, canonPrevSorted, h]
        cases b <;> simp [recBit]
      · rfl
  | pinCheckHasPrev =>
      simp [traceCondPat, traceSys, y, canonAssign]
  | checkGate i =>
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
        Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, decide_eq_true_eq]
      exact (circWireVar_prod_iff cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate
        (fun v => y v x) rfl).mpr (fun j => by rw [hcheckIn_eq x]; rfl) i
  | pinCheckOk =>
      simp only [traceCondPat, traceSys, hxor0]
      rw [hcheckW x cc.wOk cc.hwOk, cc.heOk]
      have hInHP : canonCheckIn prog T R cc D coins x (cc.eIn .hasPrev) = (lowestOne x).isSome := by
        unfold canonCheckIn; rw [Equiv.symm_apply_apply]
      have hInP : recOfBits (fun k => canonCheckIn prog T R cc D coins x (cc.eIn (.prev k))) =
          canonPrevSorted prog T R D coins x := by
        have hfn : (fun k => canonCheckIn prog T R cc D coins x (cc.eIn (.prev k))) =
            recBit (canonPrevSorted prog T R D coins x) :=
          funext fun k => by unfold canonCheckIn; rw [Equiv.symm_apply_apply]
        rw [hfn, recOfBits_recBit]
      have hInC : recOfBits (fun k => canonCheckIn prog T R cc D coins x (cc.eIn (.curr k))) =
          canonRec prog T R D coins (Fin.last _) x := by
        have hfn : (fun k => canonCheckIn prog T R cc D coins x (cc.eIn (.curr k))) =
            recBit (canonRec prog T R D coins (Fin.last _) x) :=
          funext fun k => by unfold canonCheckIn; rw [Equiv.symm_apply_apply]
        rw [hfn, recOfBits_recBit]
      rw [hInHP, hInP, hInC]
      have hfull : canonRec prog T R D coins (Fin.last (bitonicStages ν).length) =
          bitonicSort recKey (canonRec0 prog T R D coins) := by
        unfold canonRec bitonicSort; simp
      rw [hfull]
      obtain ⟨π, hπ⟩ := bitonicSort_perm recKey (canonRec0 (ν := ν) prog T R D coins)
      have hπ' : ∀ z, bitonicSort recKey (canonRec0 (ν := ν) prog T R D coins) z =
          canonRec0 prog T R D coins (π z) := fun z => congrFun hπ z
      have hπ'' : ∀ z, bitonicSort recKey (canonRec0 (ν := ν) prog T R D coins) z =
          traceRec0 R D
            (fun t => (canonStepRes prog T D coins t).memAct)
            (fun t => (canonStepRes prog T D coins t).memWr)
            (fun t => (canonStepRes prog T D coins t).memAddr)
            (fun t => (canonStepRes prog T D coins t).memVal) (π z) := hπ'
      have hsort : ∀ x₁ x₂, bitsToNat x₁ ≤ bitsToNat x₂ →
          recKey (canonRec0 prog T R D coins (π x₁)) ≤ recKey (canonRec0 prog T R D coins (π x₂)) := by
        intro x₁ x₂ hle
        rw [← hπ' x₁, ← hπ' x₂]
        exact bitonicSort_sorted recKey (canonRec0 prog T R D coins) x₁ x₂ hle
      have hmemAll := (sortedMemCheck_iff_seqMem hRw (le_of_lt hRTν) hTν D hDsupp
        (fun t => (canonStepRes prog T D coins t).memAct)
        (fun t => (canonStepRes prog T D coins t).memWr)
        (fun t => (canonStepRes prog T D coins t).memAddr)
        (fun t => (canonStepRes prog T D coins t).memVal) π hsort).mpr (by
          intro t hact hwr
          rw [canonStepRes_seqMem prog T D coins t.1 (le_of_lt t.2)]
          have hlm : (cpuStep prog (cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1)
              (coins t) (canonStepRead prog T D coins t)).isLoadMem = true :=
            (cpuStep_loadMem_props prog _ _ _).1.mpr ⟨hact, hwr⟩
          have ⟨hval, haddr⟩ := (cpuStep_loadMem_props prog _ _ _).2 hlm
          change (cpuStep prog (cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1)
              (coins t) (canonStepRead prog T D coins t)).memVal =
            (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1.mem
              (cpuStep prog (cpuOfRAM prog (canonRamRun prog T D coins t.1 (le_of_lt t.2)).1)
                (coins t) (canonStepRead prog T D coins t)).memAddr.toNat
          rw [hval, haddr]
          unfold canonStepRead; dsimp only
          simp only [← cpuStep_isLoadMem_indep prog _ (coins t) (canonStepRead prog T D coins t) 0, hlm, ↓reduceIte])
      have hxOk := hmemAll x
      dsimp only at hxOk
      rw [← hπ'' x] at hxOk
      unfold canonPrevSorted
      cases hlow : lowestOne x with
      | none =>
          rw [hlow] at hxOk; dsimp only at hxOk
          simp only [Option.isSome_none]
          unfold memPairOk at hxOk ⊢
          simpa using hxOk
      | some k =>
          rw [hlow] at hxOk; dsimp only at hxOk
          simp only [Option.isSome_some]
          rw [hfull]
          rw [← hπ'' (fun j => xor (x j) (carryMask k j))] at hxOk
          exact hxOk

/-- **Half B (Soundness & Uniqueness):** Any valid assignment `y` corresponds to an accepting
coin sequence `coins = extractCoins y` and equals `canonAssign D coins`. -/
private lemma traceValid_sound (hRw : R ≤ 2 ^ w) (hRTν : R + T < 2 ^ ν) (hTν : T < 2 ^ ν)
    (D : ℕ → BitVec w) (hDsupp : ∀ a, R ≤ a → D a = 0)
    (y : TV prog rc bc cc → (Fin ν → Bool) → Bool)
    (hvalid : traceValid prog T R rc bc cc D y) :
    let coins := extractCoins prog T R rc bc cc y
    ramAccepts prog T D coins = true ∧ y = canonAssign prog T R rc bc cc D coins := by
  intro coins
  have hxor0 : ∀ x : Fin ν → Bool, (fun k => xor (x k) false) = x := fun x => by
    funext k; cases x k <;> rfl
  -- Step 1: `constFalse` is false everywhere
  have hFalse : ∀ x, y .constFalse x = false := by
    intro x
    have h := hvalid .pinConstFalse x
    simpa [traceCondPat, traceSys, hxor0] using h
  -- Step 2: `ramGate` wires match `rc.circ.eval` everywhere
  let ramInY (x : Fin ν → Bool) : Fin (Fintype.card (RamInWire prog.length w)) → Bool :=
    fun j => y (ramInVar prog rc bc cc j) x
  have hramGate : ∀ x i, y (.ramGate i) x = rc.circ.eval (ramInY x) ⟨Fintype.card (RamInWire prog.length w) + 1 + i.1, by omega⟩ := by
    intro x
    exact (circWireVar_prod_iff rc.circ (ramInVar prog rc bc cc) .constFalse TraceVar.ramGate
      (fun v => y v x) (hFalse x)).mp (fun i => by
        have h := hvalid (.ramGate i) x
        simp [traceCondPat, traceSys, ramWire] at h
        exact h)
  have hramW : ∀ x wIdx (hw : wIdx < Fintype.card (RamInWire prog.length w) + 1 + rc.circ.numGates),
      y (ramWire prog rc bc cc wIdx) x = rc.circ.evalNat (ramInY x) wIdx := fun x wIdx hw =>
    circWireVar_evalNat rc.circ (ramInVar prog rc bc cc) .constFalse TraceVar.ramGate (fun v => y v x) (hFalse x) (hramGate x) wIdx hw
  -- Step 3: Extract `reads : Fin T → BitVec w` and define the CPU trajectory `S_y`
  let reads : Fin T → BitVec w := fun t =>
    BitVec.ofNat w (bitsToNat (fun j => y (.readVal j) (natToBits ν (R + t.1))))
  let recCpu : (t : ℕ) → t ≤ T → CPUState prog w := fun t ht =>
    Nat.rec (motive := fun k => k ≤ T → CPUState prog w)
      (fun _ => cpuInit prog w)
      (fun k ih hk => (cpuStep prog (ih (Nat.le_of_succ_le hk)) (coins ⟨k, hk⟩) (reads ⟨k, hk⟩)).next)
      t ht
  have hrecCpu_zero : recCpu 0 (Nat.zero_le T) = cpuInit prog w := rfl
  have hrecCpu_succ : ∀ t (ht : t + 1 ≤ T),
      recCpu (t + 1) ht = (cpuStep prog (recCpu t (Nat.le_of_succ_le ht)) (coins ⟨t, ht⟩) (reads ⟨t, ht⟩)).next :=
    fun _ _ => rfl
  let stepResY (t : Fin T) : CPUStepRes prog w :=
    cpuStep prog (recCpu t.1 (le_of_lt t.2)) (coins t) (reads t)
  -- Show `y (.cpu b) (natToBits (R + t)) = cpuBit (recCpu t) b` by induction on `t ≤ T`
  have hcpu_step : ∀ t (ht : t ≤ T) (b : CPUWire prog.length w),
      y (.cpu b) (natToBits ν (R + t)) = cpuBit (recCpu t ht) b := by
    intro t
    induction t with
    | zero =>
        intro _ b
        have h := hvalid (.pinCpuInit b) (natToBits ν (R + 0))
        have hval : bitsToNat (natToBits ν (R + 0)) = R := by
          rw [bitsToNat_natToBits (by omega)]; omega
        simp only [traceCondPat, traceSys, hxor0, hval, le_refl, true_or, ↓reduceIte,
          decide_eq_true_eq] at h
        exact h
    | succ t ih =>
        intro ht b
        set x1 := natToBits ν (R + (t + 1))
        set x0 := natToBits ν (R + t)
        have hx1_val : bitsToNat x1 = R + (t + 1) := bitsToNat_natToBits (by omega)
        have hlow : ∃ k : Fin ν, lowestOne x1 = some k := by
          cases hl : lowestOne x1 with
          | none => have := (lowestOne_eq_none_iff x1).mp hl; omega
          | some k => exact ⟨k, rfl⟩
        rcases hlow with ⟨k, hk⟩
        have hxPrev_eq : (fun j => xor (x1 j) (carryMask k j)) = x0 := by
          apply bitsToNat_inj
          have h1 := lowestOne_carry_add_one x1 k hk
          have h2 : bitsToNat x0 = R + t := bitsToNat_natToBits (by omega)
          omega
        have hc := hvalid (.cpuCarry k b) x1
        simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
          hx1_val, hk] at hc
        have hcond : R < R + (t + 1) ∧ R + (t + 1) ≤ R + T := ⟨by omega, by omega⟩
        rw [if_pos ⟨hcond.1, hcond.2, trivial⟩, decide_eq_true_eq, hxPrev_eq] at hc
        rw [hc, hramW x0 (rc.wNext b) (rc.hwNext b), rc.heNext]
        have hSt0 : ramInState prog w rc.eIn (ramInY x0) = recCpu t (Nat.le_of_succ_le ht) ∧
            ramInY x0 (rc.eIn .coin) = coins ⟨t, ht⟩ ∧
            ramInReadVal prog w rc.eIn (ramInY x0) = reads ⟨t, ht⟩ := by
          apply ramInState_of_cpuBit prog rc
          · intro b'; unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]; exact ih (Nat.le_of_succ_le ht) b'
          · unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]; rfl
          · intro j; unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]
            exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => y (.readVal j) x0) j).symm
        rw [hSt0.1, hSt0.2.1, hSt0.2.2, hrecCpu_succ]
  -- Helper: `ramInY` on any step row `x` with `R ≤ bitsToNat x < R + T`
  have hramIn_step : ∀ (t : Fin T),
      let x := natToBits ν (R + t.1)
      ramInState prog w rc.eIn (ramInY x) = recCpu t.1 (le_of_lt t.2) ∧
      ramInY x (rc.eIn .coin) = coins t ∧
      ramInReadVal prog w rc.eIn (ramInY x) = reads t := by
    intro t
    apply ramInState_of_cpuBit prog rc
    · intro b; unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]; exact hcpu_step t.1 (le_of_lt t.2) b
    · unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]; rfl
    · intro j; unfold ramInY ramInVar; rw [Equiv.symm_apply_apply]
      exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => y (.readVal j) (natToBits ν (R + t.1))) j).symm
  -- Step 4: `mrec 0` equals `traceRec0` of `stepResY`
  let rec0Y : (Fin ν → Bool) → MemRec w ν :=
    traceRec0 R D (fun t => (stepResY t).memAct) (fun t => (stepResY t).memWr)
      (fun t => (stepResY t).memAddr) (fun t => (stepResY t).memVal)
  have hrec0 : ∀ x b, y (.mrec 0 b) x = recBit (rec0Y x) b := by
    intro x b
    have h := hvalid (.rec0 b) x
    simp only [traceCondPat, traceSys, hxor0] at h
    by_cases hxR : bitsToNat x < R
    · rw [if_pos hxR] at h
      unfold rec0Y traceRec0 traceRec0At; rw [dif_pos hxR]
      cases b with
      | inact => simpa [recBit] using h
      | addr j =>
          simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq] at h
          rw [h]; simp only [recBit, BitVec.getLsbD_ofNat, decide_eq_true j.2, Bool.true_and]
      | time j => simpa [recBit] using h
      | wr => simpa [recBit] using h
      | val j => simpa [recBit] using h
    · rw [if_neg hxR] at h
      by_cases hxRT : bitsToNat x < R + T
      · rw [if_pos hxRT] at h
        let t : Fin T := ⟨bitsToNat x - R, by omega⟩
        have htr : rec0Y x =
            if (stepResY t).memAct then
              { inact := false, addr := (stepResY t).memAddr,
                time := natToBits ν (t.1 + 1), wr := (stepResY t).memWr,
                val := (stepResY t).memVal }
            else { inact := true, addr := 0, time := fun _ => false, wr := false, val := 0 } := by
          unfold rec0Y traceRec0 traceRec0At; rw [dif_neg hxR, dif_pos hxRT]
        rw [htr]
        have hx_eq : x = natToBits ν (R + t.1) := by
          apply bitsToNat_inj; rw [bitsToNat_natToBits (by omega)]; dsimp [t]; omega
        have hst : ramInState prog w rc.eIn (ramInY x) = recCpu t.1 (le_of_lt t.2) ∧
            ramInY x (rc.eIn .coin) = coins t ∧
            ramInReadVal prog w rc.eIn (ramInY x) = reads t := by
          rw [hx_eq]; exact hramIn_step t
        cases b with
        | inact =>
            simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
              hramW _ rc.wMemAct rc.hwMemAct, rc.heMemAct, hst.1, hst.2.1, hst.2.2,
              decide_eq_true_eq] at h
            rw [h]; cases (stepResY t).memAct <;> rfl
        | addr j =>
            simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
              hramW _ (rc.wMemAddr j) (rc.hwMemAddr j), rc.heMemAddr, hst.1, hst.2.1, hst.2.2,
              decide_eq_true_eq] at h
            rw [h]; cases hact : (stepResY t).memAct
            · simp [(cpuStep_not_memAct prog _ _ _ hact).1, recBit]
            · rfl
        | time j =>
            simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
              hramW _ rc.wMemAct rc.hwMemAct, rc.heMemAct, hst.1, hst.2.1, hst.2.2,
              decide_eq_true_eq] at h
            rw [h]; cases (stepResY t).memAct <;> rfl
        | wr =>
            simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
              hramW _ rc.wMemWr rc.hwMemWr, rc.heMemWr, hst.1, hst.2.1, hst.2.2,
              decide_eq_true_eq] at h
            rw [h]; cases hact : (stepResY t).memAct
            · simp [(cpuStep_not_memAct prog _ _ _ hact).2.1, recBit]
            · rfl
        | val j =>
            simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, ramRecSrc,
              hramW _ (rc.wMemVal j) (rc.hwMemVal j), rc.heMemVal, hst.1, hst.2.1, hst.2.2,
              decide_eq_true_eq] at h
            rw [h]; cases hact : (stepResY t).memAct
            · simp [(cpuStep_not_memAct prog _ _ _ hact).2.2, recBit]
            · rfl
      · rw [if_neg hxRT] at h
        unfold rec0Y traceRec0 traceRec0At; rw [dif_neg hxR, dif_neg hxRT]
        cases b <;> simpa [recBit] using h
  -- Step 5: Induction on Batcher stages `s ≤ S`
  have hrecS : ∀ s (hs : s ≤ (bitonicStages ν).length) x b,
      y (.mrec ⟨s, Nat.lt_succ_of_le hs⟩ b) x =
        recBit (bitonicRun recKey ((bitonicStages ν).take s) rec0Y x) b := by
    intro s
    induction s with
    | zero => intro _ x b; exact hrec0 x b
    | succ s ih =>
        intro hs x b
        let sf : Fin (bitonicStages ν).length := ⟨s, hs⟩
        let batchInY (x' : Fin ν → Bool) : Fin (Fintype.card (BatchInWire w ν)) → Bool :=
          fun j => y (batchInVar prog rc bc cc sf j) x'
        have hbg : ∀ i, y (.batchGate sf i) x =
            bc.circ.eval (batchInY x) ⟨Fintype.card (BatchInWire w ν) + 1 + i.1, by omega⟩ :=
          (circWireVar_prod_iff bc.circ (batchInVar prog rc bc cc sf) .constFalse (TraceVar.batchGate sf)
            (fun v => y v x) (hFalse x)).mp (fun i => by
              have h := hvalid (.batchGate sf i) x
              simp [traceCondPat, traceSys, batchWire] at h
              exact h)
        have hbw : y (batchWire prog rc bc cc sf (bc.wOut b)) x = bc.circ.evalNat (batchInY x) (bc.wOut b) :=
          circWireVar_evalNat bc.circ (batchInVar prog rc bc cc sf) .constFalse (TraceVar.batchGate sf)
            (fun v => y v x) (hFalse x) hbg (bc.wOut b) (bc.hwOut b)
        have hout := hvalid (.batchOut sf b) x
        simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
          decide_eq_true_eq] at hout
        change y (.mrec sf.succ b) x = _
        rw [hout, hbw, bc.heOut]
        have hAsc : batchInY x (bc.eIn .asc) = bitonicAsc ν ((bitonicStages ν)[sf.1]'sf.2).1 x := by
          unfold batchInY batchInVar; rw [Equiv.symm_apply_apply]
          have h := hvalid (.pinBatchAsc sf) x; simpa [traceCondPat, traceSys, hxor0] using h
        have hIsHi : batchInY x (bc.eIn .isHi) = x ((bitonicStages ν)[sf.1]'sf.2).2 := by
          unfold batchInY batchInVar; rw [Equiv.symm_apply_apply]
          have h := hvalid (.pinBatchIsHi sf) x; simpa [traceCondPat, traceSys, hxor0] using h
        have hSelf : recOfBits (fun k => batchInY x (bc.eIn (.self k))) =
            bitonicRun recKey ((bitonicStages ν).take s) rec0Y x := by
          have hfn : (fun k => batchInY x (bc.eIn (.self k))) =
              recBit (bitonicRun recKey ((bitonicStages ν).take s) rec0Y x) :=
            funext fun k => by
              unfold batchInY batchInVar; rw [Equiv.symm_apply_apply]
              exact ih (Nat.le_of_succ_le hs) x k
          rw [hfn, recOfBits_recBit]
        have hPart : recOfBits (fun k => batchInY x (bc.eIn (.partner k))) =
            bitonicRun recKey ((bitonicStages ν).take s) rec0Y
              (fun j => xor (x j) (bitonicMask ((bitonicStages ν)[sf.1]'sf.2).2 j)) := by
          have hfn : (fun k => batchInY x (bc.eIn (.partner k))) =
              recBit (bitonicRun recKey ((bitonicStages ν).take s) rec0Y
                (fun j => xor (x j) (bitonicMask ((bitonicStages ν)[sf.1]'sf.2).2 j))) :=
            funext fun k => by
              unfold batchInY batchInVar; rw [Equiv.symm_apply_apply]
              have hp := hvalid (.partnerCopy sf k) x
              simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
                decide_eq_true_eq] at hp
              rw [hp]
              exact ih (Nat.le_of_succ_le hs) _ k
          rw [hfn, recOfBits_recBit]
        rw [hAsc, hIsHi, hSelf, hPart, bitonicCmp_eq_step, bitonicRun_take_succ recKey (bitonicStages ν) sf rec0Y]
  -- Step 6: Extract `sortedMemCheck` from `pinCheckOk`
  have hsortedCheck : ∀ x,
      match lowestOne x with
      | none => memPairOk false (bitonicSort recKey rec0Y x) (bitonicSort recKey rec0Y x) = true
      | some k => memPairOk true (bitonicSort recKey rec0Y (fun j => xor (x j) (carryMask k j)))
                    (bitonicSort recKey rec0Y x) = true := by
    intro x
    let checkInY : Fin (Fintype.card (CheckInWire w ν)) → Bool := fun j => y (checkInVar prog rc bc cc j) x
    have hcg : ∀ i, y (.checkGate i) x = cc.circ.eval checkInY ⟨Fintype.card (CheckInWire w ν) + 1 + i.1, by omega⟩ :=
      (circWireVar_prod_iff cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate
        (fun v => y v x) (hFalse x)).mp (fun i => by
          have h := hvalid (.checkGate i) x
          simp [traceCondPat, traceSys, checkWire] at h
          exact h)
    have hcw : y (checkWire prog rc bc cc cc.wOk) x = cc.circ.evalNat checkInY cc.wOk :=
      circWireVar_evalNat cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate
        (fun v => y v x) (hFalse x) hcg cc.wOk cc.hwOk
    have hok := hvalid .pinCheckOk x
    simp only [traceCondPat, traceSys, hxor0] at hok
    rw [hcw, cc.heOk] at hok
    have hHP : checkInY (cc.eIn .hasPrev) = (lowestOne x).isSome := by
      unfold checkInY checkInVar; rw [Equiv.symm_apply_apply]
      have h := hvalid .pinCheckHasPrev x; simpa [traceCondPat, traceSys, hxor0] using h
    have hCurr : recOfBits (fun k => checkInY (cc.eIn (.curr k))) = bitonicSort recKey rec0Y x := by
      have hfn : (fun k => checkInY (cc.eIn (.curr k))) = recBit (bitonicSort recKey rec0Y x) :=
        funext fun k => by
          unfold checkInY checkInVar; rw [Equiv.symm_apply_apply]
          have hs := hrecS (bitonicStages ν).length le_rfl x k
          simpa [bitonicSort, Fin.last] using hs
      rw [hfn, recOfBits_recBit]
    rw [hHP, hCurr] at hok
    cases hlow : lowestOne x with
    | none =>
        rw [hlow] at hok; simp only [Option.isSome_none] at hok
        unfold memPairOk at hok ⊢; simpa using hok
    | some k =>
        rw [hlow] at hok; simp only [Option.isSome_some] at hok
        have hPrev : recOfBits (fun r => checkInY (cc.eIn (.prev r))) =
            bitonicSort recKey rec0Y (fun j => xor (x j) (carryMask k j)) := by
          have hfn : (fun r => checkInY (cc.eIn (.prev r))) =
              recBit (bitonicSort recKey rec0Y (fun j => xor (x j) (carryMask k j))) :=
            funext fun r => by
              unfold checkInY checkInVar; rw [Equiv.symm_apply_apply]
              have hc := hvalid (.sortedCarry k r) x
              simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
                hlow, decide_eq_true_eq] at hc
              rw [hc]
              have hs := hrecS (bitonicStages ν).length le_rfl (fun j => xor (x j) (carryMask k j)) r
              simpa [bitonicSort, Fin.last] using hs
          rw [hfn, recOfBits_recBit]
        rwa [hPrev] at hok
  -- Step 7: Apply `sortedMemCheck_iff_seqMem`
  obtain ⟨π, hπ⟩ := bitonicSort_perm recKey rec0Y
  have hπ' : ∀ z, bitonicSort recKey rec0Y z = rec0Y (π z) := fun z => congrFun hπ z
  have hsort : ∀ x₁ x₂, bitsToNat x₁ ≤ bitsToNat x₂ → recKey (rec0Y (π x₁)) ≤ recKey (rec0Y (π x₂)) := by
    intro x₁ x₂ hle; rw [← hπ' x₁, ← hπ' x₂]; exact bitonicSort_sorted recKey rec0Y x₁ x₂ hle
  have hreads_seq : ∀ t : Fin T, (stepResY t).memAct = true → (stepResY t).memWr = false →
      (stepResY t).memVal =
        seqMem D (fun s => (stepResY s).memAct) (fun s => (stepResY s).memWr)
          (fun s => (stepResY s).memAddr) (fun s => (stepResY s).memVal) t.1 (le_of_lt t.2)
          (stepResY t).memAddr.toNat := by
    refine (sortedMemCheck_iff_seqMem hRw (le_of_lt hRTν) hTν D hDsupp _ _ _ _ π hsort).mp ?_
    intro x
    have h := hsortedCheck x
    cases hlow : lowestOne x with
    | none => rw [hlow] at h; simpa [hπ'] using h
    | some k => rw [hlow] at h; simpa [hπ'] using h
  -- Step 8: Induct on `t ≤ T` to identify `recCpu t = cpuOfRAM (canonRamRun t).1`, `seqMem t = mem`, `reads = canonStepRead`, `ok = true`!
  have hsim : ∀ t (ht : t ≤ T),
      recCpu t ht = cpuOfRAM prog (canonRamRun prog T D coins t ht).1 ∧
      seqMem D (fun s => (stepResY s).memAct) (fun s => (stepResY s).memWr)
        (fun s => (stepResY s).memAddr) (fun s => (stepResY s).memVal) t ht =
        (canonRamRun prog T D coins t ht).1.mem ∧
      (canonRamRun prog T D coins t ht).2 = true ∧
      (∀ s : Fin T, s.1 < t → reads s = canonStepRead prog T D coins s) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨by rw [hrecCpu_zero, canonRamRun_zero, cpuOfRAM_init], rfl, rfl, fun s hs => by omega⟩
    | succ t ih =>
        intro ht
        rcases ih (Nat.le_of_succ_le ht) with ⟨hcpuI, hmemI, hokI, hreadsI⟩
        let tf : Fin T := ⟨t, ht⟩
        have hread_tf : reads tf = canonStepRead prog T D coins tf := by
          unfold canonStepRead
          dsimp only [tf]
          cases hlm : (cpuStep prog (cpuOfRAM prog (canonRamRun prog T D coins t (Nat.le_of_succ_le ht)).1)
              (coins tf) 0).isLoadMem
          · rw [if_neg Bool.false_ne_true]
            have hlmY : (stepResY tf).isLoadMem = false := by
              dsimp only [stepResY]; rw [hcpuI, cpuStep_isLoadMem_indep prog _ (coins tf) _ 0, hlm]
            have hall0 : ∀ j : Fin w, y (.readVal j) (natToBits ν (R + t)) = false := by
              intro j
              have hr := hvalid (.readValCheck j) (natToBits ν (R + t))
              have hbt : bitsToNat (natToBits ν (R + t)) = R + t := bitsToNat_natToBits (by omega)
              simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
                hbt] at hr
              rw [if_pos ⟨by omega, by omega⟩, hramW _ rc.wIsLoadMem rc.hwIsLoadMem, rc.heIsLoadMem,
                (hramIn_step tf).1, (hramIn_step tf).2.1, (hramIn_step tf).2.2] at hr
              change ((stepResY tf).isLoadMem || !(y (.readVal j) (natToBits ν (R + t)))) = true at hr
              rw [hlmY] at hr; cases hbit : y (.readVal j) (natToBits ν (R + t)) <;> simp_all
            dsimp only [reads, tf]; simp [hall0, bitsToNat]
          · rw [if_pos rfl]
            have hlmY : (stepResY tf).isLoadMem = true := by
              dsimp only [stepResY]; rw [hcpuI, cpuStep_isLoadMem_indep prog _ (coins tf) _ 0, hlm]
            have ⟨hact, hwr⟩ := (cpuStep_loadMem_props prog _ _ _).1.mp hlmY
            have ⟨hval, haddr⟩ := (cpuStep_loadMem_props prog _ _ _).2 hlmY
            have hseq := hreads_seq tf hact hwr
            rw [hval, haddr, hmemI, hcpuI] at hseq
            exact hseq
        have hstepEq : stepResY tf = canonStepRes prog T D coins tf := by
          unfold stepResY canonStepRes; rw [hcpuI, hread_tf]
        have hbr := canonStepRes_bridge prog T D coins tf
        have hcoinOk : ((ramStep prog (canonRamRun prog T D coins t (Nat.le_of_succ_le ht)).1 (coins tf)).2 ||
            !coins tf) = true := by
          have hc := hvalid .coinCheck (natToBits ν (R + t))
          have hbt : bitsToNat (natToBits ν (R + t)) = R + t := bitsToNat_natToBits (by omega)
          simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
            hbt] at hc
          rw [if_pos ⟨by omega, by omega⟩, hramW _ rc.wCoinUsed rc.hwCoinUsed, rc.heCoinUsed,
            (hramIn_step tf).1, (hramIn_step tf).2.1, (hramIn_step tf).2.2] at hc
          change ((stepResY tf).coinUsed || !coins tf) = true at hc
          rwa [hstepEq, hbr.2.1] at hc
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrecCpu_succ, canonRamRun_succ]; dsimp only
          change (stepResY tf).next = _; rw [hstepEq, hbr.1]
        · conv_lhs => unfold seqMem
          rw [canonRamRun_succ]; dsimp only
          rw [hmemI, show (⟨t, ht⟩ : Fin T) = tf from rfl, hstepEq, hbr.2.2]
        · rw [canonRamRun_succ]; dsimp only; rw [hokI, hcoinOk]; rfl
        · intro s hs
          by_cases hlt : s.1 < t
          · exact hreadsI s hlt
          · have heq : s = tf := Fin.ext (by dsimp [tf]; omega)
            rw [heq]; exact hread_tf
  rcases hsim T le_rfl with ⟨hcpuT, _, hokT, hreadsAll⟩
  -- Step 9: Deduce `ramAccepts prog T D coins = true`!
  have hAccept : ramAccepts prog T D coins = true := by
    have hp := hvalid .pinAccept (natToBits ν (R + T))
    have hbt : bitsToNat (natToBits ν (R + T)) = R + T := bitsToNat_natToBits (by omega)
    simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
      hbt, ↓reduceIte, Bool.and_eq_true] at hp
    rw [hcpu_step T le_rfl .halted, hcpu_step T le_rfl .accepted, hcpuT] at hp
    dsimp only [cpuBit, cpuOfRAM] at hp
    unfold ramAccepts
    rw [← canonRamRun_full prog T D coins]
    simp [hokT, hp.1, hp.2]
  -- Step 10: Prove `y = canonAssign D coins` on every constructor of `TraceVar`!
  have hstepResAll : ∀ t : Fin T, stepResY t = canonStepRes prog T D coins t := by
    intro t
    unfold stepResY canonStepRes
    rw [(hsim t.1 (le_of_lt t.2)).1, hreadsAll t t.2]
  have hrec0Eq : rec0Y = canonRec0 prog T R D coins := by
    unfold rec0Y canonRec0; simp_rw [hstepResAll]
  have hcpuAll : ∀ x b, y (.cpu b) x = cpuBit (canonCPU prog T R D coins x) b := by
    intro x b
    by_cases h : R ≤ bitsToNat x ∧ bitsToNat x ≤ R + T
    · have hx_eq : x = natToBits ν (R + (bitsToNat x - R)) := by
        apply bitsToNat_inj; rw [bitsToNat_natToBits (by omega)]; omega
      unfold canonCPU
      rw [dif_pos h]
      conv_lhs => rw [hx_eq]
      rw [hcpu_step (bitsToNat x - R) (by omega) b, (hsim (bitsToNat x - R) (by omega)).1]
    · have hp := hvalid (.pinCpuInit b) x
      simp only [traceCondPat, traceSys, hxor0] at hp
      have hor : bitsToNat x ≤ R ∨ R + T < bitsToNat x := by omega
      rw [if_pos hor, decide_eq_true_eq] at hp
      unfold canonCPU; rw [dif_neg h]; exact hp
  have hcoinAll : ∀ x, y .coin x = canonCoin T R coins x := by
    intro x
    by_cases h : R ≤ bitsToNat x ∧ bitsToNat x < R + T
    · unfold canonCoin; rw [dif_pos h]
      dsimp only [coins, extractCoins]
      congr 1; apply bitsToNat_inj; rw [bitsToNat_natToBits (by omega)]; omega
    · unfold canonCoin; rw [dif_neg h]
      have hc := hvalid .coinCheck x
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0] at hc
      rw [if_neg h, decide_eq_true_eq] at hc; exact hc
  have hreadAll : ∀ x j, y (.readVal j) x = (canonRead prog T R D coins x).getLsbD j.1 := by
    intro x j
    by_cases h : R ≤ bitsToNat x ∧ bitsToNat x < R + T
    · unfold canonRead; rw [dif_pos h]
      let t : Fin T := ⟨bitsToNat x - R, by omega⟩
      have hx_eq : x = natToBits ν (R + t.1) := by
        apply bitsToNat_inj; rw [bitsToNat_natToBits (by omega)]; dsimp [t]; omega
      rw [← hreadsAll t t.2, hx_eq]
      exact (bitVec_ofNat_bitsToNat_getLsbD (fun j => y (.readVal j) (natToBits ν (R + t.1))) j).symm
    · unfold canonRead; rw [dif_neg h]
      have hr := hvalid (.readValCheck j) x
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0] at hr
      rw [if_neg h, decide_eq_true_eq] at hr; simp [hr]
  have hramInAll : ∀ x, ramInY x = canonRamIn prog T R rc D coins x := by
    intro x; funext j; unfold ramInY ramInVar canonRamIn
    cases rc.eIn.symm j with
    | cpu b => exact hcpuAll x b
    | coin => exact hcoinAll x
    | readVal r => exact hreadAll x r
  refine ⟨hAccept, ?_⟩
  funext v x
  cases v with
  | constFalse => exact hFalse x
  | cpu b => exact hcpuAll x b
  | coin => exact hcoinAll x
  | readVal j => exact hreadAll x j
  | ramGate i => rw [hramGate x i, hramInAll x]; rfl
  | mrec s b =>
      have hs := hrecS s.1 (Nat.le_of_lt_succ s.2) x b
      rw [hrec0Eq] at hs; exact hs
  | partner s b =>
      have hp := hvalid (.partnerCopy s b) x
      simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
        decide_eq_true_eq] at hp
      rw [hp]
      have hs := hrecS s.1 (le_of_lt s.2)
        (fun j => xor (x j) (bitonicMask ((bitonicStages ν)[s.1]'s.2).2 j)) b
      rw [hrec0Eq] at hs; exact hs
  | batchAsc s =>
      have h := hvalid (.pinBatchAsc s) x; simpa [traceCondPat, traceSys, hxor0, canonAssign] using h
  | batchIsHi s =>
      have h := hvalid (.pinBatchIsHi s) x; simpa [traceCondPat, traceSys, hxor0, canonAssign] using h
  | batchGate s i =>
      let batchInY : Fin (Fintype.card (BatchInWire w ν)) → Bool := fun j => y (batchInVar prog rc bc cc s j) x
      have hbg : y (.batchGate s i) x = bc.circ.eval batchInY ⟨Fintype.card (BatchInWire w ν) + 1 + i.1, by omega⟩ :=
        (circWireVar_prod_iff bc.circ (batchInVar prog rc bc cc s) .constFalse (TraceVar.batchGate s)
          (fun v => y v x) (hFalse x)).mp (fun j => by
            have h := hvalid (.batchGate s j) x
            simp [traceCondPat, traceSys, batchWire] at h
            exact h) i
      have hbEq : batchInY = canonBatchIn prog T R bc D coins s x := by
        funext j; unfold batchInY batchInVar canonBatchIn
        cases bc.eIn.symm j with
        | asc => have h := hvalid (.pinBatchAsc s) x; simpa [traceCondPat, traceSys, hxor0] using h
        | isHi => have h := hvalid (.pinBatchIsHi s) x; simpa [traceCondPat, traceSys, hxor0] using h
        | self b => have hs := hrecS s.1 (le_of_lt s.2) x b; rw [hrec0Eq] at hs; exact hs
        | partner b =>
            have hp := hvalid (.partnerCopy s b) x
            simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
              decide_eq_true_eq] at hp
            rw [hp]
            have hs := hrecS s.1 (le_of_lt s.2)
              (fun j => xor (x j) (bitonicMask ((bitonicStages ν)[s.1]'s.2).2 j)) b
            rw [hrec0Eq] at hs; exact hs
      rw [hbg, hbEq]; rfl
  | prevSorted b =>
      dsimp only [canonAssign, canonPrevSorted]
      cases hlow : lowestOne x with
      | none =>
          have h := hvalid (.sortedZero b) x
          simp only [traceCondPat, traceSys, hxor0, hlow, ↓reduceIte, decide_eq_true_eq] at h
          rw [h]; cases b <;> simp [recBit]
      | some k =>
          have h := hvalid (.sortedCarry k b) x
          simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
            hlow, ↓reduceIte, decide_eq_true_eq] at h
          rw [h]
          have hs := hrecS (bitonicStages ν).length le_rfl (fun j => xor (x j) (carryMask k j)) b
          rw [hrec0Eq] at hs; exact hs
  | checkHasPrev =>
      have h := hvalid .pinCheckHasPrev x; simpa [traceCondPat, traceSys, hxor0, canonAssign] using h
  | checkGate i =>
      let checkInY : Fin (Fintype.card (CheckInWire w ν)) → Bool := fun j => y (checkInVar prog rc bc cc j) x
      have hcg : y (.checkGate i) x = cc.circ.eval checkInY ⟨Fintype.card (CheckInWire w ν) + 1 + i.1, by omega⟩ :=
        (circWireVar_prod_iff cc.circ (checkInVar prog rc bc cc) .constFalse TraceVar.checkGate
          (fun v => y v x) (hFalse x)).mp (fun j => by
            have h := hvalid (.checkGate j) x
            simp [traceCondPat, traceSys, checkWire] at h
            exact h) i
      have hcEq : checkInY = canonCheckIn prog T R cc D coins x := by
        funext j; unfold checkInY checkInVar canonCheckIn
        cases cc.eIn.symm j with
        | hasPrev => have h := hvalid .pinCheckHasPrev x; simpa [traceCondPat, traceSys, hxor0] using h
        | prev b =>
            unfold canonPrevSorted
            cases hlow : lowestOne x with
            | none =>
                have h := hvalid (.sortedZero b) x
                simp only [traceCondPat, traceSys, hxor0, hlow, ↓reduceIte, decide_eq_true_eq] at h
                rw [h]; cases b <;> simp [recBit]
            | some k =>
                have h := hvalid (.sortedCarry k b) x
                simp only [traceCondPat, traceSys, Fin.val_zero, ↓reduceIte, hxor0, Fin.val_one, one_ne_zero,
                  hlow, ↓reduceIte, decide_eq_true_eq] at h
                rw [h]
                have hs := hrecS (bitonicStages ν).length le_rfl (fun j => xor (x j) (carryMask k j)) b
                rw [hrec0Eq] at hs; exact hs
        | curr b =>
            have hs := hrecS (bitonicStages ν).length le_rfl x b; rw [hrec0Eq] at hs; exact hs
      rw [hcg, hcEq]; rfl

/-- Exact evaluation of `traceSys` equals `ramAcceptCount p prog T D`. -/
private lemma traceSys_eval_eq (p : ℕ) [Fact (Nat.Prime p)]
    (hRw : R ≤ 2 ^ w) (hRTν : R + T < 2 ^ ν) (hTν : T < 2 ^ ν)
    (D : ℕ → BitVec w) (hDsupp : ∀ a, R ≤ a → D a = 0) :
    (traceSys prog rc bc cc).eval (traceTab prog T R rc bc cc (K := ZMod p) D) =
      ramAcceptCount p prog T D := by
  classical
  unfold MaskedSys.eval ramAcceptCount
  simp_rw [traceSys_term_eq prog T R rc bc cc (K := ZMod p) D]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => extractCoins prog T R rc bc cc y)
    (fun c => canonAssign prog T R rc bc cc D c) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (traceValid_sound prog T R rc bc cc hRw hRTν hTν D hDsupp y hy).1
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact canonAssign_valid prog T R rc bc cc hRw hRTν hTν D hDsupp c hc
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact (traceValid_sound prog T R rc bc cc hRw hRTν hTν D hDsupp y hy).2.symm
  · intro c _
    exact extractCoins_canonAssign prog T R rc bc cc (le_of_lt hRTν) D c
  · intro _ _; rfl

end TraceSystem

/-! ### Section 8D: Polynomial-Size Row-Table Boolean Circuit for `traceTab` -/

private lemma lowestOne_eq_some_iff {ν : ℕ} (y : Fin ν → Bool) (k : Fin ν) :
    lowestOne y = some k ↔ y k = true ∧ ∀ j : Fin ν, j.1 < k.1 → y j = false := by
  induction ν with
  | zero => exact Fin.elim0 k
  | succ ν ih =>
      refine Fin.cases ?_ ?_ k
      · unfold lowestOne
        cases hy0 : y 0 <;> simp
      · intro k'
        unfold lowestOne
        cases hy0 : y 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Fin.succ_inj, exists_eq_right]
          rw [ih (fun j => y j.succ) k']
          constructor
          · rintro ⟨hk, hall⟩
            refine ⟨hk, fun j hj => Fin.cases (fun _ => hy0) (fun j' h' => hall j' (Nat.lt_of_succ_lt_succ h')) j hj⟩
          · rintro ⟨hk, hall⟩
            exact ⟨hk, fun j' hj' => hall j'.succ (Nat.succ_lt_succ hj')⟩
        · simp only [↓reduceIte, Option.some.injEq, (Fin.succ_ne_zero k').symm, false_iff, not_and]
          intro _ hall
          have h0 := hall 0 (Nat.zero_lt_succ k'.1)
          rw [hy0] at h0; exact Bool.noConfusion h0

private lemma lowestOne_isSome_eq {ν : ℕ} (y : Fin ν → Bool) :
    (lowestOne y).isSome = decide (∃ j : Fin ν, y j = true) := by
  cases h : lowestOne y with
  | none =>
      simp only [Option.isSome_none]
      symm; rw [decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      have h0 := (lowestOne_eq_none_iff y).mp h
      have htb := bitsToNat_testBit y j.1
      rw [h0, dif_pos j.2] at htb
      simp [hj] at htb
  | some k =>
      simp only [Option.isSome_some]
      symm; rw [decide_eq_true_eq]
      exact ⟨k, ((lowestOne_eq_some_iff y k).mp h).1⟩

private lemma rippleAdd_sub_add_one {ν : ℕ} (R : ℕ) (hRν : R < 2 ^ ν)
    (x : Fin ν → Bool) (hxR : R ≤ bitsToNat x) (hxlt : bitsToNat x - R + 1 < 2 ^ ν) (j : Fin ν) :
    (rippleAdd x (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) false).1 j = (bitsToNat x - R + 1).testBit j.1 := by
  have hspec := rippleAdd_spec x (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) false
  have hlt := bitsToNat_lt (rippleAdd x (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) false).1
  have hpowPos : 0 < 2 ^ ν := by positivity
  have hmod_off : bitsToNat (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) = (2 ^ ν - R + 1) % 2 ^ ν :=
    bitsToNat_natToBits (Nat.mod_lt _ hpowPos)
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hmod_off] at hspec
  have hsum_mod : (bitsToNat x + (2 ^ ν - R + 1) % 2 ^ ν) % 2 ^ ν = bitsToNat x - R + 1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : bitsToNat x + (2 ^ ν - R + 1) = (bitsToNat x - R + 1) + 2 ^ ν := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
  have hbits_eq : bitsToNat (rippleAdd x (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) false).1 =
      bitsToNat x - R + 1 := by
    rw [← Nat.mod_eq_of_lt hlt, ← hsum_mod, ← hspec]
    split_ifs
    · rw [Nat.add_mod_right]
    · simp
  rw [← hbits_eq, bitsToNat_testBit, dif_pos j.2]

private def tabInpX (nV ν w : ℕ) (inp : Fin (nV + ν + w + 3) → Bool) : Fin ν → Bool :=
  fun k => inp ⟨nV + k.1, by omega⟩

private def tabInpW (nV ν w : ℕ) (inp : Fin (nV + ν + w + 3) → Bool) : Fin w → Bool :=
  fun j => inp ⟨nV + ν + j.1, by omega⟩

private def tabInpA (nV ν w : ℕ) (inp : Fin (nV + ν + w + 3) → Bool) : Fin 3 → Bool :=
  fun q => inp ⟨nV + ν + w + q.1, by omega⟩

private def cBitOfWire {nIn : ℕ} (c : WireCirc nIn) (w : ℕ) (hw : w < nIn + 1 + c.numGates)
    {spec : (Fin nIn → Bool) → Bool} (he : ∀ inp, c.evalNat inp w = spec inp) (bound : ℕ) :
    CBit c spec bound where
  circ := c
  wire := w
  ext := WireCirc.Extends.refl c
  hbound := Nat.le_add_right _ _
  hwire := hw
  heval := he

/-- Shared row-`x` and port-`a` circuit wires computed once before per-vertex dispatch. -/
private structure SharedRowCirc (nV w ν T R : ℕ) where
  circ : WireCirc (nV + ν + w + 3)
  hbound : circ.numGates ≤ 36 * ν + 25
  wXltR : ℕ
  wXltRT : ℕ
  wXeqRT : ℕ
  wInCarryRange : ℕ
  wOutsideStep : ℕ
  wLowSome : Fin ν → ℕ
  wLowNone : ℕ
  wHasPrev : ℕ
  wDiff : Fin ν → ℕ
  wA0EqA1 : ℕ
  wCopyOk : ℕ
  wNotA0 : ℕ
  wA0AndA1 : ℕ
  wA0EqNotA1 : ℕ
  wCoinOk : ℕ
  hwXltR : wXltR < nV + ν + w + 3 + 1 + circ.numGates
  hwXltRT : wXltRT < nV + ν + w + 3 + 1 + circ.numGates
  hwXeqRT : wXeqRT < nV + ν + w + 3 + 1 + circ.numGates
  hwInCarryRange : wInCarryRange < nV + ν + w + 3 + 1 + circ.numGates
  hwOutsideStep : wOutsideStep < nV + ν + w + 3 + 1 + circ.numGates
  hwLowSome : ∀ k, wLowSome k < nV + ν + w + 3 + 1 + circ.numGates
  hwLowNone : wLowNone < nV + ν + w + 3 + 1 + circ.numGates
  hwHasPrev : wHasPrev < nV + ν + w + 3 + 1 + circ.numGates
  hwDiff : ∀ j, wDiff j < nV + ν + w + 3 + 1 + circ.numGates
  hwA0EqA1 : wA0EqA1 < nV + ν + w + 3 + 1 + circ.numGates
  hwCopyOk : wCopyOk < nV + ν + w + 3 + 1 + circ.numGates
  hwNotA0 : wNotA0 < nV + ν + w + 3 + 1 + circ.numGates
  hwA0AndA1 : wA0AndA1 < nV + ν + w + 3 + 1 + circ.numGates
  hwA0EqNotA1 : wA0EqNotA1 < nV + ν + w + 3 + 1 + circ.numGates
  hwCoinOk : wCoinOk < nV + ν + w + 3 + 1 + circ.numGates
  heXltR : ∀ inp, circ.evalNat inp wXltR = decide (bitsToNat (tabInpX nV ν w inp) < R)
  heXltRT : ∀ inp, circ.evalNat inp wXltRT = decide (bitsToNat (tabInpX nV ν w inp) < R + T)
  heXeqRT : ∀ inp, circ.evalNat inp wXeqRT = decide (bitsToNat (tabInpX nV ν w inp) = R + T)
  heInCarryRange : ∀ inp, circ.evalNat inp wInCarryRange =
    decide (R < bitsToNat (tabInpX nV ν w inp) ∧ bitsToNat (tabInpX nV ν w inp) ≤ R + T)
  heOutsideStep : ∀ inp, circ.evalNat inp wOutsideStep =
    decide (bitsToNat (tabInpX nV ν w inp) ≤ R ∨ R + T < bitsToNat (tabInpX nV ν w inp))
  heLowSome : ∀ inp k, circ.evalNat inp (wLowSome k) = decide (lowestOne (tabInpX nV ν w inp) = some k)
  heLowNone : ∀ inp, circ.evalNat inp wLowNone = decide (lowestOne (tabInpX nV ν w inp) = none)
  heHasPrev : ∀ inp, circ.evalNat inp wHasPrev = (lowestOne (tabInpX nV ν w inp)).isSome
  heDiff : ∀ inp j, circ.evalNat inp (wDiff j) =
    (rippleAdd (tabInpX nV ν w inp) (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν)) false).1 j
  heA0EqA1 : ∀ inp, circ.evalNat inp wA0EqA1 = decide (tabInpA nV ν w inp 0 = tabInpA nV ν w inp 1)
  heCopyOk : ∀ inp, circ.evalNat inp wCopyOk =
    (decide (tabInpA nV ν w inp 0 = tabInpA nV ν w inp 1) &&
     decide (tabInpA nV ν w inp 1 = tabInpA nV ν w inp 2))
  heNotA0 : ∀ inp, circ.evalNat inp wNotA0 = !(tabInpA nV ν w inp 0)
  heA0AndA1 : ∀ inp, circ.evalNat inp wA0AndA1 = (tabInpA nV ν w inp 0 && tabInpA nV ν w inp 1)
  heA0EqNotA1 : ∀ inp, circ.evalNat inp wA0EqNotA1 = decide (tabInpA nV ν w inp 0 = !(tabInpA nV ν w inp 1))
  heCoinOk : ∀ inp, circ.evalNat inp wCoinOk =
    if R ≤ bitsToNat (tabInpX nV ν w inp) ∧ bitsToNat (tabInpX nV ν w inp) < R + T then
      (tabInpA nV ν w inp 1 || !(tabInpA nV ν w inp 0))
    else decide (tabInpA nV ν w inp 0 = false)

private lemma sharedRowCirc_ex (nV w ν T R : ℕ) (hRν : R < 2 ^ ν) (hRTν : R + T < 2 ^ ν) :
    Nonempty (SharedRowCirc nV w ν T R) := by
  let ℓ := nV + ν + w + 3
  let c0 := WireCirc.empty ℓ
  let xW : Fin ν → ℕ := fun k => nV + k.1
  let a0W : ℕ := nV + ν + w
  let a1W : ℕ := nV + ν + w + 1
  let a2W : ℕ := nV + ν + w + 2
  have hxEval : ∀ (c : WireCirc ℓ) inp (k : Fin ν), c.evalNat inp (xW k) = tabInpX nV ν w inp k :=
    fun c inp k => WireCirc.evalNat_input c inp (nV + k.1) (by dsimp [ℓ]; omega)
  have ha0Eval : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a0W = tabInpA nV ν w inp 0 :=
    fun c inp => WireCirc.evalNat_input c inp a0W (by dsimp [ℓ, a0W]; omega)
  have ha1Eval : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a1W = tabInpA nV ν w inp 1 :=
    fun c inp => WireCirc.evalNat_input c inp a1W (by dsimp [ℓ, a1W]; omega)
  have ha2Eval : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a2W = tabInpA nV ν w inp 2 :=
    fun c inp => WireCirc.evalNat_input c inp a2W (by dsimp [ℓ, a2W]; omega)
  -- Constant ν-bit vectors for `R`, `R + T`, and `(2^ν - R + 1) % 2^ν`
  obtain ⟨cR⟩ := cBuildVec_ex c0 ν 1 (fun _ k => natToBits ν R k)
    (fun k c' _ => ⟨cConst c' (natToBits ν R k)⟩)
  obtain ⟨cRT⟩ := cBuildVec_ex cR.circ ν 1 (fun _ k => natToBits ν (R + T) k)
    (fun k c' _ => ⟨cConst c' (natToBits ν (R + T) k)⟩)
  obtain ⟨cOff⟩ := cBuildVec_ex cRT.circ ν 1 (fun _ k => natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν) k)
    (fun k c' _ => ⟨cConst c' (natToBits ν ((2 ^ ν - R + 1) % 2 ^ ν) k)⟩)
  have eR_Off : cR.circ.Extends cOff.circ := cRT.ext.trans cOff.ext
  -- Comparisons on `bitsToNat (tabInpX inp)`
  obtain ⟨ltX_R⟩ : Nonempty _ := ⟨cLtVec cOff.circ xW cR.wires
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun k => by have := cR.hwires k; have := eR_Off.1; omega)
    (hxEval cOff.circ)
    (fun inp k => (eR_Off.2 inp _ (cR.hwires k)).trans (cR.heval inp k))⟩
  have eR_1 : cR.circ.Extends ltX_R.circ := eR_Off.trans ltX_R.ext
  obtain ⟨ltR_X⟩ : Nonempty _ := ⟨cLtVec ltX_R.circ cR.wires xW
    (fun k => by have := cR.hwires k; have := eR_1.1; omega)
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun inp k => (eR_1.2 inp _ (cR.hwires k)).trans (cR.heval inp k))
    (hxEval ltX_R.circ)⟩
  have eRT_2 : cRT.circ.Extends ltR_X.circ := cOff.ext.trans (ltX_R.ext.trans ltR_X.ext)
  obtain ⟨ltX_RT⟩ : Nonempty _ := ⟨cLtVec ltR_X.circ xW cRT.wires
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun k => by have := cRT.hwires k; have := eRT_2.1; omega)
    (hxEval ltR_X.circ)
    (fun inp k => (eRT_2.2 inp _ (cRT.hwires k)).trans (cRT.heval inp k))⟩
  have eRT_3 : cRT.circ.Extends ltX_RT.circ := eRT_2.trans ltX_RT.ext
  obtain ⟨ltRT_X⟩ : Nonempty _ := ⟨cLtVec ltX_RT.circ cRT.wires xW
    (fun k => by have := cRT.hwires k; have := eRT_3.1; omega)
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun inp k => (eRT_3.2 inp _ (cRT.hwires k)).trans (cRT.heval inp k))
    (hxEval ltX_RT.circ)⟩
  have eRT_4 : cRT.circ.Extends ltRT_X.circ := eRT_3.trans ltRT_X.ext
  obtain ⟨eqX_RT⟩ : Nonempty _ := ⟨cEqVec ltRT_X.circ xW cRT.wires
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun k => by have := cRT.hwires k; have := eRT_4.1; omega)
    (hxEval ltRT_X.circ)
    (fun inp k => (eRT_4.2 inp _ (cRT.hwires k)).trans (cRT.heval inp k))⟩
  -- Prefix OR `seen : Fin (ν + 1) → ℕ` in `ν` gates for `lowestOne`
  have hseen : ∀ m (hm : m ≤ ν),
      ∃ (c1 : WireCirc ℓ) (wSeen : Fin (m + 1) → ℕ),
        eqX_RT.circ.Extends c1 ∧ c1.numGates ≤ eqX_RT.circ.numGates + m ∧
        (∀ k : Fin (m + 1), wSeen k < ℓ + 1 + c1.numGates) ∧
        (∀ inp (k : Fin (m + 1)), c1.evalNat inp (wSeen k) =
          decide (∃ j : Fin ν, j.1 < k.1 ∧ tabInpX nV ν w inp j = true)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨eqX_RT.circ, fun _ => ℓ, WireCirc.Extends.refl _, by simp,
          fun _ => by dsimp only; omega, fun inp k => ?_⟩
        rw [eqX_RT.circ.evalNat_false]
        have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
        subst hk0; simp
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨c1, w1, ext1, hb1, hw1, he1⟩
        let prevIdx : Fin ν := ⟨m, hm⟩
        obtain ⟨g⟩ : Nonempty _ := ⟨cGate c1 (w1 (Fin.last m)) (xW prevIdx)
          (hw1 (Fin.last m)) (by dsimp [xW, ℓ]; omega)
          (he1 · (Fin.last m)) (hxEval c1 · prevIdx) (· || ·)⟩
        refine ⟨g.circ, Fin.snoc w1 g.wire, ext1.trans g.ext, by have := g.hbound; omega, ?_, ?_⟩
        · intro k
          refine Fin.lastCases (by simp [g.hwire]) (fun j => ?_) k
          simp only [Fin.snoc_castSucc]; have := hw1 j; have := g.ext.1; omega
        · intro inp k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Fin.snoc_last]
            rw [g.heval inp]
            simp only [Fin.val_last]
            by_cases hex : ∃ j : Fin ν, j.1 < m + 1 ∧ tabInpX nV ν w inp j = true
            · rw [decide_eq_true hex]
              rcases hex with ⟨j, hjlt, hjb⟩
              by_cases hjm : j.1 < m
              · rw [decide_eq_true ⟨j, hjm, hjb⟩]; rfl
              · have hjeq : j = prevIdx := Fin.ext (by dsimp [prevIdx]; omega)
                rw [hjeq] at hjb; rw [hjb]; simp
            · rw [decide_eq_false hex]
              have h1 : ¬ ∃ j : Fin ν, j.1 < m ∧ tabInpX nV ν w inp j = true :=
                fun ⟨j, hj, hb⟩ => hex ⟨j, Nat.lt_succ_of_lt hj, hb⟩
              have h2 : tabInpX nV ν w inp prevIdx = false := by
                cases h : tabInpX nV ν w inp prevIdx
                · rfl
                · exact absurd ⟨prevIdx, Nat.lt_succ_self m, h⟩ hex
              rw [decide_eq_false h1, h2]; rfl
          · simp only [Fin.snoc_castSucc]
            exact (g.ext.2 inp _ (hw1 j)).trans (he1 inp j)
  rcases hseen ν le_rfl with ⟨cSeen, wSeen, extSeen, hbSeen, hwSeen, heSeen⟩
  obtain ⟨lowSome⟩ := cBuildVec_ex cSeen ν 1
    (fun inp k => decide (lowestOne (tabInpX nV ν w inp) = some k))
    (fun k c' hext => by
      obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' (wSeen k.castSucc) (xW k)
        (by have := hwSeen k.castSucc; have := hext.1; omega)
        (by dsimp [xW, ℓ]; omega)
        (fun inp => (hext.2 inp _ (hwSeen k.castSucc)).trans (heSeen inp k.castSucc))
        (hxEval c' · k) (fun s bit => !s && bit)⟩
      exact ⟨{
        circ := g.circ, wire := g.wire, ext := g.ext, hbound := g.hbound, hwire := g.hwire
        heval := fun inp => by
          rw [g.heval inp]
          symm; rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, lowestOne_eq_some_iff, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and,
            Bool.not_eq_true, Fin.val_castSucc]
          tauto }⟩)
  obtain ⟨lowNone⟩ : Nonempty _ := ⟨cGate lowSome.circ (wSeen (Fin.last ν)) ℓ
    (by have := hwSeen (Fin.last ν); have := lowSome.ext.1; omega) (by omega)
    (fun inp => (lowSome.ext.2 inp _ (hwSeen (Fin.last ν))).trans (heSeen inp (Fin.last ν)))
    (fun inp => lowSome.circ.evalNat_false inp) (fun s _ => !s)⟩
  -- Ripple adder for `(bitsToNat x - R + 1) mod 2^ν`
  have eOff_LN : cOff.circ.Extends lowNone.circ :=
    ltX_R.ext.trans (ltR_X.ext.trans (ltX_RT.ext.trans (ltRT_X.ext.trans (eqX_RT.ext.trans
      (extSeen.trans (lowSome.ext.trans lowNone.ext))))))
  obtain ⟨diff⟩ : Nonempty _ := ⟨cRippleAdd lowNone.circ xW cOff.wires ℓ
    (fun k => by dsimp [xW, ℓ]; omega)
    (fun k => by have := cOff.hwires k; have := eOff_LN.1; omega)
    (by omega)
    (hxEval lowNone.circ)
    (fun inp k => (eOff_LN.2 inp _ (cOff.hwires k)).trans (cOff.heval inp k))
    (fun inp => lowNone.circ.evalNat_false inp)⟩
  -- Small `a`-port and range gates
  obtain ⟨a0EqA1⟩ : Nonempty _ := ⟨cGate diff.circ a0W a1W
    (by dsimp [a0W, ℓ]; omega) (by dsimp [a1W, ℓ]; omega)
    (ha0Eval diff.circ) (ha1Eval diff.circ) (fun u v => decide (u = v))⟩
  obtain ⟨a1EqA2⟩ : Nonempty _ := ⟨cGate a0EqA1.circ a1W a2W
    (by dsimp [a1W, ℓ]; omega) (by dsimp [a2W, ℓ]; omega)
    (ha1Eval a0EqA1.circ) (ha2Eval a0EqA1.circ) (fun u v => decide (u = v))⟩
  obtain ⟨copyOk⟩ : Nonempty _ := ⟨cGate a1EqA2.circ a0EqA1.wire a1EqA2.wire
    (by have := a0EqA1.hwire; have := a1EqA2.ext.1; omega) a1EqA2.hwire
    (fun inp => (a1EqA2.ext.2 inp _ a0EqA1.hwire).trans (a0EqA1.heval inp))
    a1EqA2.heval (· && ·)⟩
  obtain ⟨notA0⟩ : Nonempty _ := ⟨cGate copyOk.circ a0W ℓ
    (by dsimp [a0W, ℓ]; omega) (by omega)
    (ha0Eval copyOk.circ) (fun inp => copyOk.circ.evalNat_false inp) (fun u _ => !u)⟩
  obtain ⟨a0AndA1⟩ : Nonempty _ := ⟨cGate notA0.circ a0W a1W
    (by dsimp [a0W, ℓ]; omega) (by dsimp [a1W, ℓ]; omega)
    (ha0Eval notA0.circ) (ha1Eval notA0.circ) (· && ·)⟩
  obtain ⟨a1OrNotA0⟩ : Nonempty _ := ⟨cGate a0AndA1.circ a1W a0W
    (by dsimp [a1W, ℓ]; omega) (by dsimp [a0W, ℓ]; omega)
    (ha1Eval a0AndA1.circ) (ha0Eval a0AndA1.circ) (fun u v => u || !v)⟩
  obtain ⟨a0EqNotA1⟩ : Nonempty _ := ⟨cGate a1OrNotA0.circ a0W a1W
    (by dsimp [a0W, ℓ]; omega) (by dsimp [a1W, ℓ]; omega)
    (ha0Eval a1OrNotA0.circ) (ha1Eval a1OrNotA0.circ) (fun u v => decide (u = !v))⟩
  -- Range combinations: `inStepRange`, `inCarryRange`, `outsideStep`, `coinOk`
  have eTail_A : diff.circ.Extends a0EqNotA1.circ :=
    a0EqA1.ext.trans (a1EqA2.ext.trans (copyOk.ext.trans (notA0.ext.trans
      (a0AndA1.ext.trans (a1OrNotA0.ext.trans a0EqNotA1.ext)))))
  have eMid_A : eqX_RT.circ.Extends a0EqNotA1.circ :=
    extSeen.trans (lowSome.ext.trans (lowNone.ext.trans (diff.ext.trans eTail_A)))
  have eXltR_A : ltX_R.circ.Extends a0EqNotA1.circ :=
    ltR_X.ext.trans (ltX_RT.ext.trans (ltRT_X.ext.trans (eqX_RT.ext.trans eMid_A)))
  have eRltX_A : ltR_X.circ.Extends a0EqNotA1.circ :=
    ltX_RT.ext.trans (ltRT_X.ext.trans (eqX_RT.ext.trans eMid_A))
  have eXltRT_A : ltX_RT.circ.Extends a0EqNotA1.circ :=
    ltRT_X.ext.trans (eqX_RT.ext.trans eMid_A)
  have eRTltX_A : ltRT_X.circ.Extends a0EqNotA1.circ :=
    eqX_RT.ext.trans eMid_A
  obtain ⟨inStep⟩ : Nonempty _ := ⟨cGate a0EqNotA1.circ ltX_R.wire ltX_RT.wire
    (by have := ltX_R.hwire; have := eXltR_A.1; omega)
    (by have := ltX_RT.hwire; have := eXltRT_A.1; omega)
    (fun inp => (eXltR_A.2 inp _ ltX_R.hwire).trans (ltX_R.heval inp))
    (fun inp => (eXltRT_A.2 inp _ ltX_RT.hwire).trans (ltX_RT.heval inp))
    (fun u v => !u && v)⟩
  obtain ⟨inCarry⟩ : Nonempty _ := ⟨cGate inStep.circ ltR_X.wire ltRT_X.wire
    (by have := ltR_X.hwire; have := eRltX_A.1; have := inStep.ext.1; omega)
    (by have := ltRT_X.hwire; have := eRTltX_A.1; have := inStep.ext.1; omega)
    (fun inp => ((eRltX_A.trans inStep.ext).2 inp _ ltR_X.hwire).trans (ltR_X.heval inp))
    (fun inp => ((eRTltX_A.trans inStep.ext).2 inp _ ltRT_X.hwire).trans (ltRT_X.heval inp))
    (fun u v => u && !v)⟩
  obtain ⟨outside⟩ : Nonempty _ := ⟨cGate inCarry.circ ltR_X.wire ltRT_X.wire
    (by have := ltR_X.hwire; have := eRltX_A.1; have := inStep.ext.1; have := inCarry.ext.1; omega)
    (by have := ltRT_X.hwire; have := eRTltX_A.1; have := inStep.ext.1; have := inCarry.ext.1; omega)
    (fun inp => ((eRltX_A.trans (inStep.ext.trans inCarry.ext)).2 inp _ ltR_X.hwire).trans (ltR_X.heval inp))
    (fun inp => ((eRTltX_A.trans (inStep.ext.trans inCarry.ext)).2 inp _ ltRT_X.hwire).trans (ltRT_X.heval inp))
    (fun u v => !u || v)⟩
  have eFin : a0EqNotA1.circ.Extends outside.circ :=
    inStep.ext.trans (inCarry.ext.trans outside.ext)
  have eNotA0_Out : notA0.circ.Extends outside.circ :=
    a0AndA1.ext.trans (a1OrNotA0.ext.trans (a0EqNotA1.ext.trans eFin))
  have eA1Or_Out : a1OrNotA0.circ.Extends outside.circ :=
    a0EqNotA1.ext.trans eFin
  obtain ⟨coinOk⟩ : Nonempty _ := ⟨cMux outside.circ inStep.wire notA0.wire a1OrNotA0.wire
    (by have := inStep.hwire; have := inCarry.ext.1; have := outside.ext.1; omega)
    (by have := notA0.hwire; have := eNotA0_Out.1; omega)
    (by have := a1OrNotA0.hwire; have := eA1Or_Out.1; omega)
    (fun inp => ((inCarry.ext.trans outside.ext).2 inp _ inStep.hwire).trans (inStep.heval inp))
    (fun inp => (eNotA0_Out.2 inp _ notA0.hwire).trans (notA0.heval inp))
    (fun inp => (eA1Or_Out.2 inp _ a1OrNotA0.hwire).trans (a1OrNotA0.heval inp))⟩
  -- Collect chain extensions into `coinOk.circ`
  have eA_Fin : a0EqNotA1.circ.Extends coinOk.circ := eFin.trans coinOk.ext
  have eDiff_Fin : diff.circ.Extends coinOk.circ := eTail_A.trans eA_Fin
  have eLN_Fin : lowNone.circ.Extends coinOk.circ := diff.ext.trans eDiff_Fin
  have eLS_Fin : lowSome.circ.Extends coinOk.circ := lowNone.ext.trans eLN_Fin
  have eSeen_Fin : cSeen.Extends coinOk.circ := lowSome.ext.trans eLS_Fin
  have eEq_Fin : eqX_RT.circ.Extends coinOk.circ := extSeen.trans eSeen_Fin
  have eXltR_Fin : ltX_R.circ.Extends coinOk.circ := eXltR_A.trans eA_Fin
  have eXltRT_Fin : ltX_RT.circ.Extends coinOk.circ := eXltRT_A.trans eA_Fin
  have eA0Eq_Fin : a0EqA1.circ.Extends coinOk.circ :=
    a1EqA2.ext.trans (copyOk.ext.trans (notA0.ext.trans (a0AndA1.ext.trans (a1OrNotA0.ext.trans (a0EqNotA1.ext.trans eA_Fin)))))
  have eCopy_Fin : copyOk.circ.Extends coinOk.circ :=
    notA0.ext.trans (a0AndA1.ext.trans (a1OrNotA0.ext.trans (a0EqNotA1.ext.trans eA_Fin)))
  have eNot_Fin : notA0.circ.Extends coinOk.circ := eNotA0_Out.trans coinOk.ext
  have eAnd_Fin : a0AndA1.circ.Extends coinOk.circ :=
    a1OrNotA0.ext.trans (a0EqNotA1.ext.trans eA_Fin)
  have hbtR : bitsToNat (natToBits ν R) = R := bitsToNat_natToBits hRν
  have hbtRT : bitsToNat (natToBits ν (R + T)) = R + T := bitsToNat_natToBits hRTν
  exact ⟨{
    circ := coinOk.circ
    hbound := by
      have h1 := cR.hbound; have h2 := cRT.hbound; have h3 := cOff.hbound
      have h4 := ltX_R.hbound; have h5 := ltR_X.hbound; have h6 := ltX_RT.hbound
      have h7 := ltRT_X.hbound; have h8 := eqX_RT.hbound; have h9 := lowSome.hbound
      have h10 := lowNone.hbound; have h11 := diff.hbound; have h12 := a0EqA1.hbound
      have h13 := a1EqA2.hbound; have h14 := copyOk.hbound; have h15 := notA0.hbound
      have h16 := a0AndA1.hbound; have h17 := a1OrNotA0.hbound; have h18 := a0EqNotA1.hbound
      have h19 := inStep.hbound; have h20 := inCarry.hbound; have h21 := outside.hbound
      have h22 := coinOk.hbound
      simp only [c0, WireCirc.empty] at h1
      omega
    wXltR := ltX_R.wire
    wXltRT := ltX_RT.wire
    wXeqRT := eqX_RT.wire
    wInCarryRange := inCarry.wire
    wOutsideStep := outside.wire
    wLowSome := lowSome.wires
    wLowNone := lowNone.wire
    wHasPrev := wSeen (Fin.last ν)
    wDiff := diff.sumW
    wA0EqA1 := a0EqA1.wire
    wCopyOk := copyOk.wire
    wNotA0 := notA0.wire
    wA0AndA1 := a0AndA1.wire
    wA0EqNotA1 := a0EqNotA1.wire
    wCoinOk := coinOk.wire
    hwXltR := by have := ltX_R.hwire; have := eXltR_Fin.1; omega
    hwXltRT := by have := ltX_RT.hwire; have := eXltRT_Fin.1; omega
    hwXeqRT := by have := eqX_RT.hwire; have := eEq_Fin.1; omega
    hwInCarryRange := by have := inCarry.hwire; have := outside.ext.1; have := coinOk.ext.1; omega
    hwOutsideStep := by have := outside.hwire; have := coinOk.ext.1; omega
    hwLowSome := fun k => by have := lowSome.hwires k; have := eLS_Fin.1; omega
    hwLowNone := by have := lowNone.hwire; have := eLN_Fin.1; omega
    hwHasPrev := by have := hwSeen (Fin.last ν); have := eSeen_Fin.1; omega
    hwDiff := fun j => by have := diff.hsumW j; have := eDiff_Fin.1; omega
    hwA0EqA1 := by have := a0EqA1.hwire; have := eA0Eq_Fin.1; omega
    hwCopyOk := by have := copyOk.hwire; have := eCopy_Fin.1; omega
    hwNotA0 := by have := notA0.hwire; have := eNot_Fin.1; omega
    hwA0AndA1 := by have := a0AndA1.hwire; have := eAnd_Fin.1; omega
    hwA0EqNotA1 := by have := a0EqNotA1.hwire; have := eA_Fin.1; omega
    hwCoinOk := coinOk.hwire
    heXltR := fun inp => by rw [eXltR_Fin.2 inp _ ltX_R.hwire, ltX_R.heval inp, hbtR]
    heXltRT := fun inp => by rw [eXltRT_Fin.2 inp _ ltX_RT.hwire, ltX_RT.heval inp, hbtRT]
    heXeqRT := fun inp => by
      rw [eEq_Fin.2 inp _ eqX_RT.hwire, eqX_RT.heval inp]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      constructor
      · intro h; rw [h, hbtRT]
      · intro h; apply bitsToNat_inj; rw [h, hbtRT]
    heInCarryRange := fun inp => by
      rw [(outside.ext.trans coinOk.ext).2 inp _ inCarry.hwire, inCarry.heval inp, hbtR, hbtRT]
      rw [Bool.eq_iff_iff]; simp
    heOutsideStep := fun inp => by
      rw [coinOk.ext.2 inp _ outside.hwire, outside.heval inp, hbtR, hbtRT]
      rw [Bool.eq_iff_iff]; simp
    heLowSome := fun inp k => by rw [eLS_Fin.2 inp _ (lowSome.hwires k), lowSome.heval inp k]
    heLowNone := fun inp => by
      rw [eLN_Fin.2 inp _ lowNone.hwire, lowNone.heval inp]
      have h1 := lowestOne_isSome_eq (tabInpX nV ν w inp)
      have h2 : (decide (∃ j : Fin ν, j.1 < ν ∧ tabInpX nV ν w inp j = true)) =
          (lowestOne (tabInpX nV ν w inp)).isSome := by
        rw [h1]; congr 1; exact propext ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.2, h⟩⟩
      simp only [Fin.val_last, h2]
      cases lowestOne (tabInpX nV ν w inp) <;> rfl
    heHasPrev := fun inp => by
      rw [eSeen_Fin.2 inp _ (hwSeen (Fin.last ν)), heSeen inp (Fin.last ν), lowestOne_isSome_eq]
      congr 1; exact propext ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.2, h⟩⟩
    heDiff := fun inp j => by rw [eDiff_Fin.2 inp _ (diff.hsumW j), diff.hsumEval inp j]
    heA0EqA1 := fun inp => by rw [eA0Eq_Fin.2 inp _ a0EqA1.hwire, a0EqA1.heval inp]
    heCopyOk := fun inp => by rw [eCopy_Fin.2 inp _ copyOk.hwire, copyOk.heval inp]
    heNotA0 := fun inp => by rw [eNot_Fin.2 inp _ notA0.hwire, notA0.heval inp]
    heA0AndA1 := fun inp => by rw [eAnd_Fin.2 inp _ a0AndA1.hwire, a0AndA1.heval inp]
    heA0EqNotA1 := fun inp => by rw [eA_Fin.2 inp _ a0EqNotA1.hwire, a0EqNotA1.heval inp]
    heCoinOk := fun inp => by
      rw [coinOk.heval inp, hbtR, hbtRT]
      have hcond : ((!decide (bitsToNat (tabInpX nV ν w inp) < R) &&
          decide (bitsToNat (tabInpX nV ν w inp) < R + T)) = true) ↔
          (R ≤ bitsToNat (tabInpX nV ν w inp) ∧ bitsToNat (tabInpX nV ν w inp) < R + T) := by
        simp
      by_cases h : R ≤ bitsToNat (tabInpX nV ν w inp) ∧ bitsToNat (tabInpX nV ν w inp) < R + T
      · rw [if_pos (hcond.mpr h), if_pos h]
      · rw [if_neg (mt hcond.mp h), if_neg h]
        cases tabInpA nV ν w inp 0 <;> rfl }⟩

section TraceTableCircuit

variable {w ν : ℕ} (prog : RAMProgram) (T R : ℕ)
variable (rc : StandaloneRamCirc prog w) (bc : StandaloneBatchCirc w ν) (cc : StandaloneCheckCirc w ν)

/-- Pure word-parameterized version of `traceCondPat` taking `word : BitVec w` and `a : Fin 3 → Bool`. -/
private def traceCondPatWord : TF prog rc bc cc → (Fin ν → Bool) → BitVec w → (Fin 3 → Bool) → Bool
  | .pinConstFalse, _, _, a => decide (a 0 = false)
  | .pinCpuInit b, x, _, a =>
      if bitsToNat x ≤ R ∨ R + T < bitsToNat x then
        decide (a 0 = cpuBit (cpuInit prog w) b)
      else true
  | .cpuCarry k _, x, _, a =>
      if R < bitsToNat x ∧ bitsToNat x ≤ R + T ∧ lowestOne x = some k then
        decide (a 0 = a 1)
      else true
  | .pinAccept, x, _, a =>
      if bitsToNat x = R + T then a 0 && a 1 else true
  | .ramGate i, _, _, a =>
      decide (a 0 = rc.circ.fn i (a 1) (a 2))
  | .coinCheck, x, _, a =>
      if R ≤ bitsToNat x ∧ bitsToNat x < R + T then (a 1 || !a 0) else decide (a 0 = false)
  | .readValCheck _, x, _, a =>
      if R ≤ bitsToNat x ∧ bitsToNat x < R + T then (a 1 || !a 0) else decide (a 0 = false)
  | .rec0 b, x, word, a =>
      let idx := bitsToNat x
      if idx < R then
        match b with
        | .inact => decide (a 0 = false)
        | .addr j => decide (a 0 = idx.testBit j.1)
        | .time _ => decide (a 0 = false)
        | .wr => decide (a 0 = true)
        | .val j => decide (a 0 = word.getLsbD j.1)
      else if idx < R + T then
        match b with
        | .inact => decide (a 0 = !(a 1))
        | .addr _ => decide (a 0 = a 1)
        | .time j => decide (a 0 = (a 1 && (idx - R + 1).testBit j.1))
        | .wr => decide (a 0 = a 1)
        | .val _ => decide (a 0 = a 1)
      else
        match b with
        | .inact => decide (a 0 = true)
        | _ => decide (a 0 = false)
  | .partnerCopy _ _, _, _, a => decide (a 0 = a 1)
  | .pinBatchAsc s, x, _, a => decide (a 0 = bitonicAsc ν ((bitonicStages ν)[s.1]'s.2).1 x)
  | .pinBatchIsHi s, x, _, a => decide (a 0 = x ((bitonicStages ν)[s.1]'s.2).2)
  | .batchGate _ i, _, _, a => decide (a 0 = bc.circ.fn i (a 1) (a 2))
  | .batchOut _ _, _, _, a => decide (a 0 = a 1)
  | .sortedCarry k _, x, _, a =>
      if lowestOne x = some k then decide (a 0 = a 1) else true
  | .sortedZero _, x, _, a =>
      if lowestOne x = none then decide (a 0 = false) else true
  | .pinCheckHasPrev, x, _, a => decide (a 0 = (lowestOne x).isSome)
  | .checkGate i, _, _, a => decide (a 0 = cc.circ.fn i (a 1) (a 2))
  | .pinCheckOk, _, _, a => a 0

private lemma traceCondPatWord_eq (D : ℕ → BitVec w) (f : TF prog rc bc cc)
    (x : Fin ν → Bool) (a : Fin 3 → Bool) :
    traceCondPat prog T R rc bc cc D f x
      (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 ((traceSys prog rc bc cc).deg_le f)⟩) =
    traceCondPatWord prog T R rc bc cc f x (if bitsToNat x < R then D (bitsToNat x) else 0) a := by
  cases f with
  | rec0 b =>
      unfold traceCondPat traceCondPatWord
      by_cases hxR : bitsToNat x < R
      · simp only [hxR, ↓reduceIte]
        cases b <;> rfl
      · simp only [hxR, ↓reduceIte]
        by_cases hxRT : bitsToNat x < R + T
        · simp only [hxRT, ↓reduceIte]; cases b <;> rfl
        · simp only [hxRT, ↓reduceIte]; cases b <;> rfl
  | _ => rfl

/-- Single-vertex circuit for `rec0 b` (≤ 8 gates) given `SharedRowCirc`. -/
private lemma singleRec0Bit_ex (nV : ℕ) (hRν : R < 2 ^ ν) (hRTν : R + T < 2 ^ ν)
    (sh : SharedRowCirc nV w ν T R) (c' : WireCirc (nV + ν + w + 3)) (hext : sh.circ.Extends c')
    (b : RecWire w ν) :
    Nonempty (CBit c' (fun inp =>
      traceCondPatWord prog T R rc bc cc (.rec0 b)
        (tabInpX nV ν w inp) (BitVec.ofNat w (bitsToNat (tabInpW nV ν w inp))) (tabInpA nV ν w inp)) 8) := by
  let ℓ := nV + ν + w + 3
  let a0W := nV + ν + w
  let a1W := nV + ν + w + 1
  have ha0 : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a0W = tabInpA nV ν w inp 0 :=
    fun c inp => WireCirc.evalNat_input c inp a0W (by dsimp [a0W, ℓ]; omega)
  have ha1 : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a1W = tabInpA nV ν w inp 1 :=
    fun c inp => WireCirc.evalNat_input c inp a1W (by dsimp [a1W, ℓ]; omega)
  cases b with
  | inact =>
      obtain ⟨m1⟩ : Nonempty _ := ⟨cMux c' sh.wXltRT a0W sh.wA0EqNotA1
        (by have := sh.hwXltRT; have := hext.1; omega)
        (by dsimp [a0W, ℓ]; omega)
        (by have := sh.hwA0EqNotA1; have := hext.1; omega)
        (fun inp => (hext.2 inp _ sh.hwXltRT).trans (sh.heXltRT inp))
        (ha0 c')
        (fun inp => (hext.2 inp _ sh.hwA0EqNotA1).trans (sh.heA0EqNotA1 inp))⟩
      obtain ⟨m2⟩ : Nonempty _ := ⟨cMux m1.circ sh.wXltR m1.wire sh.wNotA0
        (by have := sh.hwXltR; have := hext.1; have := m1.ext.1; omega)
        m1.hwire
        (by have := sh.hwNotA0; have := hext.1; have := m1.ext.1; omega)
        (fun inp => ((hext.trans m1.ext).2 inp _ sh.hwXltR).trans (sh.heXltR inp))
        m1.heval
        (fun inp => ((hext.trans m1.ext).2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))⟩
      exact ⟨{
        circ := m2.circ, wire := m2.wire, ext := m1.ext.trans m2.ext
        hbound := by have := m1.hbound; have := m2.hbound; omega
        hwire := m2.hwire
        heval := fun inp => by
          rw [m2.heval inp]; unfold traceCondPatWord; dsimp only
          by_cases h1 : bitsToNat (tabInpX nV ν w inp) < R
          · simp [h1]
          · by_cases h2 : bitsToNat (tabInpX nV ν w inp) < R + T <;> simp [h1, h2] }⟩
  | addr j =>
      let wBit : ℕ := if j.1 < ν then nV + j.1 else ℓ
      have hwBit : wBit < ℓ + 1 + c'.numGates := by dsimp only [wBit]; split_ifs <;> omega
      have heBit : ∀ inp, c'.evalNat inp wBit = (bitsToNat (tabInpX nV ν w inp)).testBit j.1 := by
        intro inp; rw [bitsToNat_testBit]
        dsimp only [wBit]
        split_ifs with hj
        · exact WireCirc.evalNat_input c' inp (nV + j.1) (by omega)
        · exact c'.evalNat_false inp
      obtain ⟨g0⟩ : Nonempty _ := ⟨cGate c' a0W wBit (by dsimp [a0W, ℓ]; omega) hwBit
        (ha0 c') heBit (fun u v => decide (u = v))⟩
      obtain ⟨m1⟩ : Nonempty _ := ⟨cMux g0.circ sh.wXltRT sh.wNotA0 sh.wA0EqA1
        (by have := sh.hwXltRT; have := hext.1; have := g0.ext.1; omega)
        (by have := sh.hwNotA0; have := hext.1; have := g0.ext.1; omega)
        (by have := sh.hwA0EqA1; have := hext.1; have := g0.ext.1; omega)
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwXltRT).trans (sh.heXltRT inp))
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp))⟩
      obtain ⟨m2⟩ : Nonempty _ := ⟨cMux m1.circ sh.wXltR m1.wire g0.wire
        (by have := sh.hwXltR; have := hext.1; have := g0.ext.1; have := m1.ext.1; omega)
        m1.hwire
        (by have := g0.hwire; have := m1.ext.1; omega)
        (fun inp => ((hext.trans (g0.ext.trans m1.ext)).2 inp _ sh.hwXltR).trans (sh.heXltR inp))
        m1.heval
        (fun inp => (m1.ext.2 inp _ g0.hwire).trans (g0.heval inp))⟩
      exact ⟨{
        circ := m2.circ, wire := m2.wire, ext := g0.ext.trans (m1.ext.trans m2.ext)
        hbound := by have := g0.hbound; have := m1.hbound; have := m2.hbound; omega
        hwire := m2.hwire
        heval := fun inp => by
          rw [m2.heval inp]; unfold traceCondPatWord; dsimp only
          by_cases h1 : bitsToNat (tabInpX nV ν w inp) < R
          · simp [h1]
          · by_cases h2 : bitsToNat (tabInpX nV ν w inp) < R + T <;> simp [h1, h2] }⟩
  | time j =>
      obtain ⟨g0⟩ : Nonempty _ := ⟨cGate c' a1W (sh.wDiff j)
        (by dsimp [a1W, ℓ]; omega) (by have := sh.hwDiff j; have := hext.1; omega)
        (ha1 c') (fun inp => (hext.2 inp _ (sh.hwDiff j)).trans (sh.heDiff inp j)) (· && ·)⟩
      obtain ⟨g1⟩ : Nonempty _ := ⟨cGate g0.circ a0W g0.wire
        (by dsimp [a0W, ℓ]; omega) g0.hwire (ha0 g0.circ) g0.heval (fun u v => decide (u = v))⟩
      obtain ⟨m1⟩ : Nonempty _ := ⟨cMux g1.circ sh.wXltRT sh.wNotA0 g1.wire
        (by have := sh.hwXltRT; have := hext.1; have := g0.ext.1; have := g1.ext.1; omega)
        (by have := sh.hwNotA0; have := hext.1; have := g0.ext.1; have := g1.ext.1; omega)
        g1.hwire
        (fun inp => ((hext.trans (g0.ext.trans g1.ext)).2 inp _ sh.hwXltRT).trans (sh.heXltRT inp))
        (fun inp => ((hext.trans (g0.ext.trans g1.ext)).2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))
        g1.heval⟩
      obtain ⟨m2⟩ : Nonempty _ := ⟨cMux m1.circ sh.wXltR m1.wire sh.wNotA0
        (by have := sh.hwXltR; have := hext.1; have := g0.ext.1; have := g1.ext.1; have := m1.ext.1; omega)
        m1.hwire
        (by have := sh.hwNotA0; have := hext.1; have := g0.ext.1; have := g1.ext.1; have := m1.ext.1; omega)
        (fun inp => ((hext.trans (g0.ext.trans (g1.ext.trans m1.ext))).2 inp _ sh.hwXltR).trans (sh.heXltR inp))
        m1.heval
        (fun inp => ((hext.trans (g0.ext.trans (g1.ext.trans m1.ext))).2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))⟩
      exact ⟨{
        circ := m2.circ, wire := m2.wire, ext := g0.ext.trans (g1.ext.trans (m1.ext.trans m2.ext))
        hbound := by have := g0.hbound; have := g1.hbound; have := m1.hbound; have := m2.hbound; omega
        hwire := m2.hwire
        heval := fun inp => by
          rw [m2.heval inp]; unfold traceCondPatWord; dsimp only
          by_cases h1 : bitsToNat (tabInpX nV ν w inp) < R
          · simp [h1]
          · by_cases h2 : bitsToNat (tabInpX nV ν w inp) < R + T
            · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
              rw [rippleAdd_sub_add_one R hRν (tabInpX nV ν w inp) (by omega) (by omega) j]
            · simp [h1, h2] }⟩
  | wr =>
      obtain ⟨m1⟩ : Nonempty _ := ⟨cMux c' sh.wXltRT sh.wNotA0 sh.wA0EqA1
        (by have := sh.hwXltRT; have := hext.1; omega)
        (by have := sh.hwNotA0; have := hext.1; omega)
        (by have := sh.hwA0EqA1; have := hext.1; omega)
        (fun inp => (hext.2 inp _ sh.hwXltRT).trans (sh.heXltRT inp))
        (fun inp => (hext.2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))
        (fun inp => (hext.2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp))⟩
      obtain ⟨m2⟩ : Nonempty _ := ⟨cMux m1.circ sh.wXltR m1.wire a0W
        (by have := sh.hwXltR; have := hext.1; have := m1.ext.1; omega)
        m1.hwire
        (by dsimp [a0W, ℓ]; omega)
        (fun inp => ((hext.trans m1.ext).2 inp _ sh.hwXltR).trans (sh.heXltR inp))
        m1.heval
        (ha0 m1.circ)⟩
      exact ⟨{
        circ := m2.circ, wire := m2.wire, ext := m1.ext.trans m2.ext
        hbound := by have := m1.hbound; have := m2.hbound; omega
        hwire := m2.hwire
        heval := fun inp => by
          rw [m2.heval inp]; unfold traceCondPatWord; dsimp only
          by_cases h1 : bitsToNat (tabInpX nV ν w inp) < R
          · simp [h1]
          · by_cases h2 : bitsToNat (tabInpX nV ν w inp) < R + T <;> simp [h1, h2] }⟩
  | val j =>
      let wWordBit : ℕ := nV + ν + j.1
      obtain ⟨g0⟩ : Nonempty _ := ⟨cGate c' a0W wWordBit
        (by dsimp [a0W, ℓ]; omega) (by dsimp [wWordBit, ℓ]; omega)
        (ha0 c')
        (fun inp => WireCirc.evalNat_input c' inp wWordBit (by dsimp [wWordBit, ℓ]; omega))
        (fun u v => decide (u = v))⟩
      obtain ⟨m1⟩ : Nonempty _ := ⟨cMux g0.circ sh.wXltRT sh.wNotA0 sh.wA0EqA1
        (by have := sh.hwXltRT; have := hext.1; have := g0.ext.1; omega)
        (by have := sh.hwNotA0; have := hext.1; have := g0.ext.1; omega)
        (by have := sh.hwA0EqA1; have := hext.1; have := g0.ext.1; omega)
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwXltRT).trans (sh.heXltRT inp))
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))
        (fun inp => ((hext.trans g0.ext).2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp))⟩
      obtain ⟨m2⟩ : Nonempty _ := ⟨cMux m1.circ sh.wXltR m1.wire g0.wire
        (by have := sh.hwXltR; have := hext.1; have := g0.ext.1; have := m1.ext.1; omega)
        m1.hwire
        (by have := g0.hwire; have := m1.ext.1; omega)
        (fun inp => ((hext.trans (g0.ext.trans m1.ext)).2 inp _ sh.hwXltR).trans (sh.heXltR inp))
        m1.heval
        (fun inp => (m1.ext.2 inp _ g0.hwire).trans (g0.heval inp))⟩
      exact ⟨{
        circ := m2.circ, wire := m2.wire, ext := g0.ext.trans (m1.ext.trans m2.ext)
        hbound := by have := g0.hbound; have := m1.hbound; have := m2.hbound; omega
        hwire := m2.hwire
        heval := fun inp => by
          rw [m2.heval inp]; unfold traceCondPatWord; dsimp only
          by_cases h1 : bitsToNat (tabInpX nV ν w inp) < R
          · simp only [h1, decide_true, ↓reduceIte]
            rw [bitVec_ofNat_bitsToNat_getLsbD (tabInpW nV ν w inp) j]; rfl
          · by_cases h2 : bitsToNat (tabInpX nV ν w inp) < R + T <;> simp [h1, h2] }⟩

/-- Single-vertex table-bit circuit (≤ 8 gates) for any `optF : Option (TF prog rc bc cc)`. -/
private lemma singleVertBit_ex (nV : ℕ) (hRν : R < 2 ^ ν) (hRTν : R + T < 2 ^ ν)
    (sh : SharedRowCirc nV w ν T R) (c' : WireCirc (nV + ν + w + 3)) (hext : sh.circ.Extends c')
    (optF : Option (TF prog rc bc cc)) :
    Nonempty (CBit c' (fun inp =>
      match optF with
      | none =>
          decide (tabInpA nV ν w inp 0 = tabInpA nV ν w inp 1) &&
          decide (tabInpA nV ν w inp 1 = tabInpA nV ν w inp 2)
      | some f =>
          traceCondPatWord prog T R rc bc cc f
            (tabInpX nV ν w inp) (BitVec.ofNat w (bitsToNat (tabInpW nV ν w inp))) (tabInpA nV ν w inp)) 8) := by
  let ℓ := nV + ν + w + 3
  let a0W := nV + ν + w
  let a1W := nV + ν + w + 1
  let a2W := nV + ν + w + 2
  have ha0 : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a0W = tabInpA nV ν w inp 0 :=
    fun c inp => WireCirc.evalNat_input c inp a0W (by dsimp [a0W, ℓ]; omega)
  have ha1 : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a1W = tabInpA nV ν w inp 1 :=
    fun c inp => WireCirc.evalNat_input c inp a1W (by dsimp [a1W, ℓ]; omega)
  have ha2 : ∀ (c : WireCirc ℓ) inp, c.evalNat inp a2W = tabInpA nV ν w inp 2 :=
    fun c inp => WireCirc.evalNat_input c inp a2W (by dsimp [a2W, ℓ]; omega)
  cases optF with
  | none =>
      exact ⟨cBitOfWire c' sh.wCopyOk (by have := sh.hwCopyOk; have := hext.1; omega)
        (fun inp => (hext.2 inp _ sh.hwCopyOk).trans (sh.heCopyOk inp)) 8⟩
  | some f =>
      cases f with
      | pinConstFalse =>
          exact ⟨cBitOfWire c' sh.wNotA0 (by have := sh.hwNotA0; have := hext.1; omega)
            (fun inp => by
              rw [hext.2 inp _ sh.hwNotA0, sh.heNotA0 inp]
              dsimp only [traceCondPatWord]; cases tabInpA nV ν w inp 0 <;> rfl) 8⟩
      | pinCpuInit b =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' sh.wOutsideStep a0W
            (by have := sh.hwOutsideStep; have := hext.1; omega) (by dsimp [a0W, ℓ]; omega)
            (fun inp => (hext.2 inp _ sh.hwOutsideStep).trans (sh.heOutsideStep inp))
            (ha0 c') (fun out a0 => !out || decide (a0 = cpuBit (cpuInit prog w) b))⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by
              rw [g.heval inp]; dsimp only [traceCondPatWord]
              by_cases h : bitsToNat (tabInpX nV ν w inp) ≤ R ∨ R + T < bitsToNat (tabInpX nV ν w inp) <;>
                simp [h] }⟩
      | cpuCarry k _ =>
          obtain ⟨g1⟩ : Nonempty _ := ⟨cGate c' sh.wInCarryRange (sh.wLowSome k)
            (by have := sh.hwInCarryRange; have := hext.1; omega)
            (by have := sh.hwLowSome k; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwInCarryRange).trans (sh.heInCarryRange inp))
            (fun inp => (hext.2 inp _ (sh.hwLowSome k)).trans (sh.heLowSome inp k)) (· && ·)⟩
          obtain ⟨g2⟩ : Nonempty _ := ⟨cGate g1.circ g1.wire sh.wA0EqA1
            g1.hwire (by have := sh.hwA0EqA1; have := hext.1; have := g1.ext.1; omega)
            g1.heval (fun inp => ((hext.trans g1.ext).2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp))
            (fun cond eq => !cond || eq)⟩
          exact ⟨{
            circ := g2.circ, wire := g2.wire, ext := g1.ext.trans g2.ext
            hbound := by have := g1.hbound; have := g2.hbound; omega
            hwire := g2.hwire
            heval := fun inp => by
              rw [g2.heval inp]; dsimp only [traceCondPatWord]
              by_cases h : R < bitsToNat (tabInpX nV ν w inp) ∧
                  bitsToNat (tabInpX nV ν w inp) ≤ R + T ∧ lowestOne (tabInpX nV ν w inp) = some k
              · simp [h.1, h.2.1, h.2.2]
              · have hc : (decide (R < bitsToNat (tabInpX nV ν w inp) ∧ bitsToNat (tabInpX nV ν w inp) ≤ R + T) &&
                    decide (lowestOne (tabInpX nV ν w inp) = some k)) = false := by
                  rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
                rw [if_neg h, hc]; rfl }⟩
      | pinAccept =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' sh.wXeqRT sh.wA0AndA1
            (by have := sh.hwXeqRT; have := hext.1; omega)
            (by have := sh.hwA0AndA1; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwXeqRT).trans (sh.heXeqRT inp))
            (fun inp => (hext.2 inp _ sh.hwA0AndA1).trans (sh.heA0AndA1 inp))
            (fun eq ab => !eq || ab)⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by
              rw [g.heval inp]; dsimp only [traceCondPatWord]
              by_cases h : bitsToNat (tabInpX nV ν w inp) = R + T <;> simp [h] }⟩
      | ramGate i =>
          obtain ⟨g1⟩ : Nonempty _ := ⟨cGate c' a1W a2W
            (by dsimp [a1W, ℓ]; omega) (by dsimp [a2W, ℓ]; omega) (ha1 c') (ha2 c') (rc.circ.fn i)⟩
          obtain ⟨g2⟩ : Nonempty _ := ⟨cGate g1.circ a0W g1.wire
            (by dsimp [a0W, ℓ]; omega) g1.hwire (ha0 g1.circ) g1.heval (fun u v => decide (u = v))⟩
          exact ⟨{
            circ := g2.circ, wire := g2.wire, ext := g1.ext.trans g2.ext
            hbound := by have := g1.hbound; have := g2.hbound; omega
            hwire := g2.hwire
            heval := fun inp => by rw [g2.heval inp]; rfl }⟩
      | coinCheck =>
          exact ⟨cBitOfWire c' sh.wCoinOk (by have := sh.hwCoinOk; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwCoinOk).trans (sh.heCoinOk inp)) 8⟩
      | readValCheck _ =>
          exact ⟨cBitOfWire c' sh.wCoinOk (by have := sh.hwCoinOk; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwCoinOk).trans (sh.heCoinOk inp)) 8⟩
      | rec0 b =>
          exact singleRec0Bit_ex prog T R rc bc cc nV hRν hRTν sh c' hext b
      | partnerCopy _ _ =>
          exact ⟨cBitOfWire c' sh.wA0EqA1 (by have := sh.hwA0EqA1; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp)) 8⟩
      | pinBatchAsc s =>
          by_cases hp : ((bitonicStages ν)[s.1]'s.2).1.1 + 1 < ν
          · obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' a0W (nV + (((bitonicStages ν)[s.1]'s.2).1.1 + 1))
              (by dsimp [a0W, ℓ]; omega) (by omega)
              (ha0 c')
              (fun inp => WireCirc.evalNat_input c' inp (nV + (((bitonicStages ν)[s.1]'s.2).1.1 + 1)) (by omega))
              (fun u v => decide (u = !v))⟩
            exact ⟨{
              circ := g.circ, wire := g.wire, ext := g.ext
              hbound := by have := g.hbound; omega
              hwire := g.hwire
              heval := fun inp => by
                rw [g.heval inp]; simp only [traceCondPatWord, bitonicAsc, hp, ↓reduceDIte]; rfl }⟩
          · exact ⟨cBitOfWire c' a0W (by dsimp [a0W, ℓ]; omega)
              (fun inp => by
                rw [ha0 c' inp]; simp only [traceCondPatWord, bitonicAsc, hp, ↓reduceDIte]
                cases tabInpA nV ν w inp 0 <;> rfl) 8⟩
      | pinBatchIsHi s =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' a0W (nV + ((bitonicStages ν)[s.1]'s.2).2.1)
            (by dsimp [a0W, ℓ]; omega) (by omega)
            (ha0 c')
            (fun inp => WireCirc.evalNat_input c' inp (nV + ((bitonicStages ν)[s.1]'s.2).2.1) (by omega))
            (fun u v => decide (u = v))⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by rw [g.heval inp]; rfl }⟩
      | batchGate _ i =>
          obtain ⟨g1⟩ : Nonempty _ := ⟨cGate c' a1W a2W
            (by dsimp [a1W, ℓ]; omega) (by dsimp [a2W, ℓ]; omega) (ha1 c') (ha2 c') (bc.circ.fn i)⟩
          obtain ⟨g2⟩ : Nonempty _ := ⟨cGate g1.circ a0W g1.wire
            (by dsimp [a0W, ℓ]; omega) g1.hwire (ha0 g1.circ) g1.heval (fun u v => decide (u = v))⟩
          exact ⟨{
            circ := g2.circ, wire := g2.wire, ext := g1.ext.trans g2.ext
            hbound := by have := g1.hbound; have := g2.hbound; omega
            hwire := g2.hwire
            heval := fun inp => by rw [g2.heval inp]; rfl }⟩
      | batchOut _ _ =>
          exact ⟨cBitOfWire c' sh.wA0EqA1 (by have := sh.hwA0EqA1; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp)) 8⟩
      | sortedCarry k _ =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' (sh.wLowSome k) sh.wA0EqA1
            (by have := sh.hwLowSome k; have := hext.1; omega)
            (by have := sh.hwA0EqA1; have := hext.1; omega)
            (fun inp => (hext.2 inp _ (sh.hwLowSome k)).trans (sh.heLowSome inp k))
            (fun inp => (hext.2 inp _ sh.hwA0EqA1).trans (sh.heA0EqA1 inp))
            (fun cond eq => !cond || eq)⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by
              rw [g.heval inp]; dsimp only [traceCondPatWord]
              by_cases h : lowestOne (tabInpX nV ν w inp) = some k <;> simp [h] }⟩
      | sortedZero _ =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' sh.wLowNone sh.wNotA0
            (by have := sh.hwLowNone; have := hext.1; omega)
            (by have := sh.hwNotA0; have := hext.1; omega)
            (fun inp => (hext.2 inp _ sh.hwLowNone).trans (sh.heLowNone inp))
            (fun inp => (hext.2 inp _ sh.hwNotA0).trans (sh.heNotA0 inp))
            (fun cond na0 => !cond || na0)⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by
              rw [g.heval inp]; dsimp only [traceCondPatWord]
              by_cases h : lowestOne (tabInpX nV ν w inp) = none <;> simp [h] }⟩
      | pinCheckHasPrev =>
          obtain ⟨g⟩ : Nonempty _ := ⟨cGate c' a0W sh.wHasPrev
            (by dsimp [a0W, ℓ]; omega) (by have := sh.hwHasPrev; have := hext.1; omega)
            (ha0 c') (fun inp => (hext.2 inp _ sh.hwHasPrev).trans (sh.heHasPrev inp))
            (fun u v => decide (u = v))⟩
          exact ⟨{
            circ := g.circ, wire := g.wire, ext := g.ext
            hbound := by have := g.hbound; omega
            hwire := g.hwire
            heval := fun inp => by rw [g.heval inp]; rfl }⟩
      | checkGate i =>
          obtain ⟨g1⟩ : Nonempty _ := ⟨cGate c' a1W a2W
            (by dsimp [a1W, ℓ]; omega) (by dsimp [a2W, ℓ]; omega) (ha1 c') (ha2 c') (cc.circ.fn i)⟩
          obtain ⟨g2⟩ : Nonempty _ := ⟨cGate g1.circ a0W g1.wire
            (by dsimp [a0W, ℓ]; omega) g1.hwire (ha0 g1.circ) g1.heval (fun u v => decide (u = v))⟩
          exact ⟨{
            circ := g2.circ, wire := g2.wire, ext := g1.ext.trans g2.ext
            hbound := by have := g1.hbound; have := g2.hbound; omega
            hwire := g2.hwire
            heval := fun inp => by rw [g2.heval inp]; rfl }⟩
      | pinCheckOk =>
          exact ⟨cBitOfWire c' a0W (by dsimp [a0W, ℓ]; omega) (ha0 c') 8⟩

/-- Full fan-in-2 Boolean circuit computing the table entry `(v, x, word, a) ↦ tableBool`. -/
private lemma traceTableCirc_ex (hRν : R < 2 ^ ν) (hRTν : R + T < 2 ^ ν)
    (numPos : ℕ) (vertFac : Fin numPos → Option (TF prog rc bc cc)) :
    let nV := Nat.clog 2 (numPos + 1)
    let ℓ_tab := nV + ν + w + 3
    ∃ (C : WireCirc ℓ_tab) (tabOut : Fin (ℓ_tab + 1 + C.numGates)),
      C.numGates ≤ 14 * numPos + 36 * ν + 30 ∧
      ∀ (D : ℕ → BitVec w) (v : Fin numPos) (x : Fin ν → Bool) (a : Fin 3 → Bool),
        let word : BitVec w := if bitsToNat x < R then D (bitsToNat x) else 0
        let inp : Fin ℓ_tab → Bool := fun j =>
          if h1 : j.1 < nV then Nat.testBit v.1 j.1
          else if h2 : j.1 < nV + ν then x ⟨j.1 - nV, by omega⟩
          else if h3 : j.1 < nV + ν + w then word.getLsbD (j.1 - (nV + ν))
          else a ⟨j.1 - (nV + ν + w), by omega⟩
        C.eval inp tabOut =
          match vertFac v with
          | none => decide (a 0 = a 1) && decide (a 1 = a 2)
          | some f =>
              traceCondPat prog T R rc bc cc D f x
                (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 ((traceSys prog rc bc cc).deg_le f)⟩) := by
  intro nV ℓ_tab
  obtain ⟨sh⟩ := sharedRowCirc_ex nV w ν T R hRν hRTν
  let vertSpec (inp : Fin ℓ_tab → Bool) (v : Fin numPos) : Bool :=
    match vertFac v with
    | none =>
        decide (tabInpA nV ν w inp 0 = tabInpA nV ν w inp 1) &&
        decide (tabInpA nV ν w inp 1 = tabInpA nV ν w inp 2)
    | some f =>
        traceCondPatWord prog T R rc bc cc f
          (tabInpX nV ν w inp) (BitVec.ofNat w (bitsToNat (tabInpW nV ν w inp))) (tabInpA nV ν w inp)
  obtain ⟨vVec⟩ := cBuildVec_ex sh.circ numPos 8 vertSpec
    (fun v c' hext => singleVertBit_ex prog T R rc bc cc nV hRν hRTν sh c' hext (vertFac v))
  obtain ⟨mux⟩ : Nonempty _ := ⟨cMuxTree nV vVec.circ
    (sel := fun inp k => inp ⟨k.1, by omega⟩)
    (leaves := fun inp idx => if h : idx.1 < numPos then vertSpec inp ⟨idx.1, h⟩ else false)
    (fun k => k.1)
    (fun idx => if h : idx.1 < numPos then vVec.wires ⟨idx.1, h⟩ else ℓ_tab)
    (fun k => by omega)
    (fun idx => by
      split_ifs with h
      · exact vVec.hwires ⟨idx.1, h⟩
      · omega)
    (fun inp k => WireCirc.evalNat_input vVec.circ inp k.1 (by omega))
    (fun inp idx => by
      split_ifs with h
      · exact vVec.heval inp ⟨idx.1, h⟩
      · exact vVec.circ.evalNat_false inp)⟩
  refine ⟨mux.circ, ⟨mux.wire, mux.hwire⟩, ?_, ?_⟩
  · have h1 := sh.hbound; have h2 := vVec.hbound; have h3 := mux.hbound
    have hpow : 2 ^ nV ≤ 2 * (numPos + 1) := pow_clog_le_two_mul (numPos + 1) (by omega)
    omega
  · intro D v x a word inp
    have hev : mux.circ.eval inp ⟨mux.wire, mux.hwire⟩ = mux.circ.evalNat inp mux.wire := by
      unfold WireCirc.evalNat; rw [dif_pos mux.hwire]
    rw [hev, mux.heval inp]
    have hv_lt : v.1 < 2 ^ nV := by
      have h1 : numPos + 1 ≤ 2 ^ nV := Nat.le_pow_clog (by norm_num : 1 < 2) (numPos + 1)
      have := v.2; omega
    have hsel_eq : bitsToNat (fun k : Fin nV => inp ⟨k.1, by dsimp [ℓ_tab]; omega⟩) = v.1 := by
      have hfn : (fun k : Fin nV => inp ⟨k.1, by dsimp [ℓ_tab]; omega⟩) =
          fun k : Fin nV => Nat.testBit v.1 k.1 := by
        funext k; dsimp only [inp]; rw [dif_pos k.2]
      rw [hfn, bitsToNat_of_testBit v.1 hv_lt]
    simp only [hsel_eq, v.2, ↓reduceDIte]
    have hX : tabInpX nV ν w inp = x := by
      funext k; dsimp only [tabInpX, inp]
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hW : BitVec.ofNat w (bitsToNat (tabInpW nV ν w inp)) = word := by
      have hfn : tabInpW nV ν w inp = fun j : Fin w => word.getLsbD j.1 := by
        funext j; dsimp only [tabInpW, inp]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        congr 1; omega
      rw [hfn, bitsToNat_bitVec_getLsbD]
      exact BitVec.eq_of_toNat_eq (by simp)
    have hA : tabInpA nV ν w inp = a := by
      funext q; dsimp only [tabInpA, inp]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    dsimp only [vertSpec]
    have hvf : (⟨v.1, v.2⟩ : Fin numPos) = v := rfl
    rw [hvf, hX, hW, hA]
    cases hopt : vertFac v with
    | none => rfl
    | some f => exact (traceCondPatWord_eq prog T R rc bc cc D f x a).symm

end TraceTableCircuit

/-- **Proof of Lemma 8.1(2) with polynomial-size row-table circuit.** -/
theorem part2_circuit_proof :
    ∃ C₃ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram) (T R : ℕ),
      1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
      let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
      R + 2 * T < 2 ^ ν ∧ 2 ^ ν ≤ 2 * (R + 2 * T) ∧
      ∃ (numPos numEdges : ℕ)
        (src dst : Fin numEdges → Fin numPos)
        (shift : Fin numEdges → (Fin ν → Bool))
        (localDeg : Fin numPos → ℕ)
        (localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ _e : Fin numEdges, Fin 1 × Bool)
        (localPort_valid : ∀ v p',
          let info := localPort v p'
          (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
        (tableOf : (ℕ → BitVec w) → ∀ v : Fin numPos,
          (Fin ν → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
        numPos ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        numEdges ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        (∀ v : Fin numPos, localDeg v ≤ 3) ∧
        (Function.Injective (fun vp : Σ v : Fin numPos, Fin (localDeg v) =>
          localPort vp.1 vp.2)) ∧
        (∀ e : Fin numEdges,
          shift e = (fun _ => false) ∨
          (∃ k : Fin ν, shift e = fun j => decide (j.1 ≤ k.1)) ∨
          (∃ q : Fin ν, shift e = fun j => decide (j = q))) ∧
        (∀ D v x a, tableOf D v x a = 0 ∨ tableOf D v x a = 1) ∧
        (∀ D₁ D₂ v x, R ≤ bitsToNat x → tableOf D₁ v x = tableOf D₂ v x) ∧
        (∀ D₁ D₂ v x, bitsToNat x < R → D₁ (bitsToNat x) = D₂ (bitsToNat x) →
          tableOf D₁ v x = tableOf D₂ v x) ∧
        (let nV := Nat.clog 2 (numPos + 1)
         let ℓ_tab := nV + ν + w + 3
         ∃ (g_tab : ℕ)
           (in1 in2 : Fin g_tab → ℕ)
           (hin1 : ∀ i : Fin g_tab, in1 i < ℓ_tab + 1 + i.1)
           (hin2 : ∀ i : Fin g_tab, in2 i < ℓ_tab + 1 + i.1)
           (gateFn : Fin g_tab → Bool → Bool → Bool)
           (tabOut : Fin (ℓ_tab + 1 + g_tab)),
           g_tab ≤ C₃ * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
           let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
             Fin.foldl g_tab
               (fun wv i =>
                 Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                   (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                             (wv ⟨in2 i, by have := hin2 i; omega⟩)))
               (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
           ∀ (D : ℕ → BitVec w) (v : Fin numPos) (x : Fin ν → Bool) (a : Fin 3 → Bool)
             (hv : localDeg v ≤ 3),
             let word : BitVec w := if bitsToNat x < R then D (bitsToNat x) else 0
             let inp : Fin ℓ_tab → Bool := fun j =>
               if h1 : j.1 < nV then Nat.testBit v.1 j.1
               else if h2 : j.1 < nV + ν then x ⟨j.1 - nV, by omega⟩
               else if h3 : j.1 < nV + ν + w then word.getLsbD (j.1 - (nV + ν))
               else a ⟨j.1 - (nV + ν + w), by omega⟩
             tableOf D v x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hv⟩) =
               if circEval inp tabOut then (1 : ZMod p) else 0) ∧
        (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
          ({ mu := ν
             numPos := numPos
             numEdges := numEdges
             src := src
             dst := dst
             shift := shift
             width := fun _ => 1
             localDeg := localDeg
             localPort := localPort
             localPort_valid := localPort_valid
             table := tableOf D } : MaskedNet (ZMod p)).value =
            ramAcceptCount p prog T D) := by
  refine ⟨50000, fun p _ w prog T R hw hT hR hRw => ?_⟩
  dsimp only
  set ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
  have hlt_pow : R + 2 * T < 2 ^ ν := by
    have h1 : R + 2 * T + 1 ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num : 1 < 2) (R + 2 * T + 1)
    omega
  have hle_pow : 2 ^ ν ≤ 2 * (R + 2 * T) := by
    have hνpos : 1 ≤ ν := by
      by_contra h0
      have hν0 : ν = 0 := by omega
      have h1 : R + 2 * T + 1 ≤ 2 ^ 0 := hν0 ▸ Nat.le_pow_clog (by norm_num : 1 < 2) (R + 2 * T + 1)
      omega
    have hpred : 2 ^ (ν - 1) < R + 2 * T + 1 := by
      by_contra hge
      have hle : ν ≤ ν - 1 := Nat.clog_le_of_le_pow (by omega)
      omega
    have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  refine ⟨hlt_pow, hle_pow, ?_⟩
  obtain ⟨rc⟩ := ramStepCirc_ex prog w
  obtain ⟨bc⟩ := batcherStepCirc_ex w ν
  obtain ⟨cc⟩ := memCheckCirc_ex w ν
  obtain ⟨H, facOf, tabLift, hnVar, hnFac, hHshift, hH01, hHloc, hHpt, hHeval⟩ :=
    (traceSys prog rc bc cc).toHost
  obtain ⟨numPos, numEdges, src, dst, shift, localDeg, localPort, localPort_valid, tableMap, vertKind,
      hPos, hEdges, hDeg, hInj, hShift, h01, hLoc, hPt, hVal⟩ := H.compile
  have hnumPos_le : numPos ≤ 3000 * ((prog.length + 1) * (w + ν + 1) ^ 4) := by
    have hS : (bitonicStages ν).length ≤ ν * ν := bitonicStages_length_le ν
    have hrc := rc.hbound
    have hbc := bc.hbound
    have hcc := cc.hbound
    rw [hnFac, card_traceFac] at hPos
    set A := w + ν + 1
    have hA1 : 1 ≤ A := by omega
    have hwA : w ≤ A := by omega
    have hνA : ν ≤ A := by omega
    have hL1 : 1 ≤ prog.length + 1 := Nat.succ_pos prog.length
    have hA_le2 : A ≤ A ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hA1
    have hA2_le3 : A ^ 2 ≤ A ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
    have hA3_le4 : A ^ 3 ≤ A ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
    have hrcA : rc.circ.numGates ≤ 160 * ((prog.length + 1) * A ^ 2) := by
      have h1 : w * w ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hwA hwA
      have h12 : 12 * w * w = 12 * (w * w) := by ring
      have h2 : w ≤ A ^ 2 := le_trans hwA hA_le2
      have h3 : 1 ≤ A ^ 2 := le_trans hA1 hA_le2
      have hLw : prog.length * w ≤ prog.length * A ^ 2 := Nat.mul_le_mul_left _ h2
      have hL1A : prog.length ≤ prog.length * A ^ 2 := Nat.le_mul_of_pos_right _ h3
      have hsplit : 160 * ((prog.length + 1) * A ^ 2) = 160 * (prog.length * A ^ 2) + 160 * A ^ 2 := by ring
      have hexp : (prog.length + 130) * w = prog.length * w + 130 * w := by ring
      omega
    have hS_A : (bitonicStages ν).length ≤ A ^ 2 :=
      le_trans hS (by rw [sq]; exact Nat.mul_le_mul hνA hνA)
    have hrecA : 2 * w + ν + 2 ≤ 3 * A := by omega
    have hbcA : bc.circ.numGates ≤ 40 * A := hbc
    have hccA : cc.circ.numGates ≤ 10 * A := by omega
    have hSA : (bitonicStages ν).length * (2 * w + ν + 2) ≤ 3 * A ^ 3 := by
      calc (bitonicStages ν).length * (2 * w + ν + 2) ≤ A ^ 2 * (3 * A) := Nat.mul_le_mul hS_A hrecA
        _ = 3 * A ^ 3 := by ring
    have hSB : (bitonicStages ν).length * bc.circ.numGates ≤ 40 * A ^ 3 := by
      calc (bitonicStages ν).length * bc.circ.numGates ≤ A ^ 2 * (40 * A) := Nat.mul_le_mul hS_A hbcA
        _ = 40 * A ^ 3 := by ring
    have hcpuA : prog.length + 1 + 8 * w + 2 ≤ 11 * ((prog.length + 1) * A) := by
      have h1 : prog.length + 1 ≤ (prog.length + 1) * A := Nat.le_mul_of_pos_right _ hA1
      have h2 : w ≤ (prog.length + 1) * A := le_trans hwA (Nat.le_mul_of_pos_left _ hL1)
      have h3 : 1 ≤ (prog.length + 1) * A := le_trans hA1 (Nat.le_mul_of_pos_left _ hL1)
      omega
    have hνCpu : ν * (prog.length + 1 + 8 * w + 2) ≤ 11 * ((prog.length + 1) * A ^ 2) := by
      calc ν * (prog.length + 1 + 8 * w + 2) ≤ A * (11 * ((prog.length + 1) * A)) := Nat.mul_le_mul hνA hcpuA
        _ = 11 * ((prog.length + 1) * A ^ 2) := by ring
    have hνRec : ν * (2 * w + ν + 2) ≤ 3 * A ^ 2 := by
      calc ν * (2 * w + ν + 2) ≤ A * (3 * A) := Nat.mul_le_mul hνA hrecA
        _ = 3 * A ^ 2 := by ring
    have hA_pow : A ≤ A ^ 4 ∧ A ^ 2 ≤ A ^ 4 ∧ A ^ 3 ≤ A ^ 4 :=
      ⟨le_trans hA_le2 (le_trans hA2_le3 hA3_le4), le_trans hA2_le3 hA3_le4, hA3_le4⟩
    have hM1 : A ^ 4 ≤ (prog.length + 1) * A ^ 4 := Nat.le_mul_of_pos_left _ hL1
    have hM2 : (prog.length + 1) * A ^ 2 ≤ (prog.length + 1) * A ^ 4 := Nat.mul_le_mul_left _ hA_pow.2.1
    have hM3 : (prog.length + 1) * A ≤ (prog.length + 1) * A ^ 4 := Nat.mul_le_mul_left _ hA_pow.1
    omega
  refine ⟨numPos, numEdges, src, dst, shift, localDeg, localPort, localPort_valid,
    fun D => tableMap (tabLift (traceTab prog T R rc bc cc (K := ZMod p) D)),
    ?_, ?_, hDeg, hInj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `numPos ≤ 50000 * (prog.length + 1) * (w + ν + 1) ^ 4`
    rw [mul_assoc 50000 (prog.length + 1) ((w + ν + 1) ^ 4)]
    omega
  · -- `numEdges ≤ 50000 * (prog.length + 1) * (w + ν + 1) ^ 4`
    have hS : (bitonicStages ν).length ≤ ν * ν := bitonicStages_length_le ν
    have hrc := rc.hbound
    have hbc := bc.hbound
    have hcc := cc.hbound
    rw [hnVar, hnFac, card_traceVar, card_traceFac] at hEdges
    set A := w + ν + 1
    have hA1 : 1 ≤ A := by omega
    have hwA : w ≤ A := by omega
    have hνA : ν ≤ A := by omega
    have hL1 : 1 ≤ prog.length + 1 := Nat.succ_pos prog.length
    have hA_le2 : A ≤ A ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hA1
    have hA2_le3 : A ^ 2 ≤ A ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
    have hA3_le4 : A ^ 3 ≤ A ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
    have hrcA : rc.circ.numGates ≤ 160 * ((prog.length + 1) * A ^ 2) := by
      have h1 : w * w ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hwA hwA
      have h12 : 12 * w * w = 12 * (w * w) := by ring
      have h2 : w ≤ A ^ 2 := le_trans hwA hA_le2
      have h3 : 1 ≤ A ^ 2 := le_trans hA1 hA_le2
      have hLw : prog.length * w ≤ prog.length * A ^ 2 := Nat.mul_le_mul_left _ h2
      have hL1A : prog.length ≤ prog.length * A ^ 2 := Nat.le_mul_of_pos_right _ h3
      have hsplit : 160 * ((prog.length + 1) * A ^ 2) = 160 * (prog.length * A ^ 2) + 160 * A ^ 2 := by ring
      have hexp : (prog.length + 130) * w = prog.length * w + 130 * w := by ring
      omega
    have hS_A : (bitonicStages ν).length ≤ A ^ 2 :=
      le_trans hS (by rw [sq]; exact Nat.mul_le_mul hνA hνA)
    have hrecA : 2 * w + ν + 2 ≤ 3 * A := by omega
    have hbcA : bc.circ.numGates ≤ 40 * A := hbc
    have hccA : cc.circ.numGates ≤ 10 * A := by omega
    have hSA : (bitonicStages ν).length * (2 * w + ν + 2) ≤ 3 * A ^ 3 := by
      calc (bitonicStages ν).length * (2 * w + ν + 2) ≤ A ^ 2 * (3 * A) := Nat.mul_le_mul hS_A hrecA
        _ = 3 * A ^ 3 := by ring
    have hS1A : ((bitonicStages ν).length + 1) * (2 * w + ν + 2) ≤ 6 * A ^ 3 := by
      have : ((bitonicStages ν).length + 1) * (2 * w + ν + 2) =
          (bitonicStages ν).length * (2 * w + ν + 2) + (2 * w + ν + 2) := by ring
      have : A ≤ A ^ 3 := le_trans hA_le2 hA2_le3
      omega
    have hSB : (bitonicStages ν).length * bc.circ.numGates ≤ 40 * A ^ 3 := by
      calc (bitonicStages ν).length * bc.circ.numGates ≤ A ^ 2 * (40 * A) := Nat.mul_le_mul hS_A hbcA
        _ = 40 * A ^ 3 := by ring
    have hcpuA : prog.length + 1 + 8 * w + 2 ≤ 11 * ((prog.length + 1) * A) := by
      have h1 : prog.length + 1 ≤ (prog.length + 1) * A := Nat.le_mul_of_pos_right _ hA1
      have h2 : w ≤ (prog.length + 1) * A := le_trans hwA (Nat.le_mul_of_pos_left _ hL1)
      have h3 : 1 ≤ (prog.length + 1) * A := le_trans hA1 (Nat.le_mul_of_pos_left _ hL1)
      omega
    have hνCpu : ν * (prog.length + 1 + 8 * w + 2) ≤ 11 * ((prog.length + 1) * A ^ 2) := by
      calc ν * (prog.length + 1 + 8 * w + 2) ≤ A * (11 * ((prog.length + 1) * A)) := Nat.mul_le_mul hνA hcpuA
        _ = 11 * ((prog.length + 1) * A ^ 2) := by ring
    have hνRec : ν * (2 * w + ν + 2) ≤ 3 * A ^ 2 := by
      calc ν * (2 * w + ν + 2) ≤ A * (3 * A) := Nat.mul_le_mul hνA hrecA
        _ = 3 * A ^ 2 := by ring
    have hA_pow : A ≤ A ^ 4 ∧ A ^ 2 ≤ A ^ 4 ∧ A ^ 3 ≤ A ^ 4 :=
      ⟨le_trans hA_le2 (le_trans hA2_le3 hA3_le4), le_trans hA2_le3 hA3_le4, hA3_le4⟩
    have hM1 : A ^ 4 ≤ (prog.length + 1) * A ^ 4 := Nat.le_mul_of_pos_left _ hL1
    have hM2 : (prog.length + 1) * A ^ 2 ≤ (prog.length + 1) * A ^ 4 := Nat.mul_le_mul_left _ hA_pow.2.1
    have hM3 : (prog.length + 1) * A ≤ (prog.length + 1) * A ^ 4 := Nat.mul_le_mul_left _ hA_pow.1
    rw [mul_assoc 50000 (prog.length + 1) (A ^ 4)]
    omega
  · -- Shifts in `{0} ∪ {carryMask k} ∪ {bitonicMask q}`
    intro e
    rcases hShift e with h0 | ⟨f, p', he⟩
    · exact Or.inl h0
    · rcases hHshift f p' with ⟨f₀, p₀, hf⟩
      rw [he, hf]
      exact traceSys_shifts prog rc bc cc f₀ p₀
  · -- `{0, 1}` table entries
    intro D v x a
    exact h01 _ (hH01 _ (traceTab_01 prog T R rc bc cc D)) v x a
  · -- `R ≤ bitsToNat x` → independent of `D`
    intro D₁ D₂ v x hx
    exact hLoc _ _ x (hHloc _ _ x (fun f => traceTab_indep_ge prog T R rc bc cc D₁ D₂ f x hx)) v
  · -- `bitsToNat x < R` → depends only on `D (bitsToNat x)`
    intro D₁ D₂ v x hx hD
    exact hLoc _ _ x (hHloc _ _ x (fun f => traceTab_dep_lt prog T R rc bc cc D₁ D₂ f x hx hD)) v
  · -- Fan-in-2 Boolean circuit computing `tableOf D v x a`
    dsimp only
    let vertFac : Fin numPos → Option (TF prog rc bc cc) := fun v => (vertKind v).map facOf
    obtain ⟨C, tabOut, hC_gates, hC_eval⟩ :=
      traceTableCirc_ex prog T R rc bc cc (by omega) (by omega) numPos vertFac
    refine ⟨C.numGates, C.in1, C.in2, C.hin1, C.hin2, C.fn, tabOut, ?_, ?_⟩
    · set A := w + ν + 1
      have hA1 : 1 ≤ A := by omega
      have hL1 : 1 ≤ prog.length + 1 := Nat.succ_pos prog.length
      have hA4_pos : 1 ≤ A ^ 4 := by
        have h1 : 1 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA1 hA1
        have h2 : A ^ 4 = A ^ 2 * A ^ 2 := by ring
        rw [h2]; exact Nat.mul_le_mul h1 h1
      have hA_le4 : A ≤ A ^ 4 := by
        have h1 : A ≤ A ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hA1
        have h2 : A ^ 2 ≤ A ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
        have h3 : A ^ 3 ≤ A ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hA1
        exact le_trans h1 (le_trans h2 h3)
      have hLA4_pos : 1 ≤ (prog.length + 1) * A ^ 4 := Nat.mul_le_mul hL1 hA4_pos
      have hsq : ((prog.length + 1) * A ^ 4) ≤ (prog.length + 1) ^ 2 * A ^ 8 := by
        have heq : (prog.length + 1) ^ 2 * A ^ 8 =
            ((prog.length + 1) * A ^ 4) * ((prog.length + 1) * A ^ 4) := by ring
        rw [heq]
        exact Nat.le_mul_of_pos_right _ hLA4_pos
      have hν_le : ν ≤ (prog.length + 1) ^ 2 * A ^ 8 := by
        have h1 : ν ≤ A := by omega
        have h2 : A ≤ (prog.length + 1) * A ^ 4 := le_trans hA_le4 (Nat.le_mul_of_pos_left _ hL1)
        exact le_trans h1 (le_trans h2 hsq)
      have h1_le : 1 ≤ (prog.length + 1) ^ 2 * A ^ 8 := le_trans hLA4_pos hsq
      rw [mul_assoc 50000 ((prog.length + 1) ^ 2) (A ^ 8)]
      omega
    · intro D v x a hv
      let word : BitVec w := if bitsToNat x < R then D (bitsToNat x) else 0
      let inp : Fin (Nat.clog 2 (numPos + 1) + ν + w + 3) → Bool := fun j =>
        if h1 : j.1 < Nat.clog 2 (numPos + 1) then Nat.testBit v.1 j.1
        else if h2 : j.1 < Nat.clog 2 (numPos + 1) + ν then x ⟨j.1 - Nat.clog 2 (numPos + 1), by omega⟩
        else if h3 : j.1 < Nat.clog 2 (numPos + 1) + ν + w then word.getLsbD (j.1 - (Nat.clog 2 (numPos + 1) + ν))
        else a ⟨j.1 - (Nat.clog 2 (numPos + 1) + ν + w), by omega⟩
      change (tableMap (tabLift (traceTab prog T R rc bc cc D)) v x fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hv⟩) =
        if C.eval inp tabOut then (1 : ZMod p) else 0
      rw [hPt _ v x a hv]
      have hce' := hC_eval D v x a
      dsimp only at hce'
      have hce_inp : ∀ {inp' : Fin (Nat.clog 2 (numPos + 1) + ν + w + 3) → Bool} {rhs : Bool},
          C.eval inp' tabOut = rhs → (∀ j, inp j = inp' j) → C.eval inp tabOut = rhs := by
        intro inp' rhs heq hpt
        have : inp = inp' := funext hpt
        rw [this, heq]
      rw [hce_inp hce' (fun _ => rfl)]
      dsimp only [vertFac]
      have hopt : vertKind v = none ∨ ∃ f, vertKind v = some f := by
        cases vertKind v
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      rcases hopt with hvk | ⟨f, hvk⟩
      · simp only [hvk, Option.map_none]
        by_cases h01 : a 0 = a 1 <;> by_cases h12 : a 1 = a 2 <;> simp [h01, h12]
      · simp only [hvk, Option.map_some, hHpt, traceTab]
  · -- Exact evaluation equals `ramAcceptCount p prog T D`
    intro D hDsupp
    rw [hVal, hHeval]
    exact traceSys_eval_eq prog T R rc bc cc p hRw (by omega) (by omega) D hDsupp

end SimpleOmega94.TraceNetworkCircuit

end

open SimpleOmega94 in
theorem solution :
    ∃ C₃ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram) (T R : ℕ),
      1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
      let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
      R + 2 * T < 2 ^ ν ∧ 2 ^ ν ≤ 2 * (R + 2 * T) ∧
      ∃ (numPos numEdges : ℕ)
        (src dst : Fin numEdges → Fin numPos)
        (shift : Fin numEdges → (Fin ν → Bool))
        (localDeg : Fin numPos → ℕ)
        (localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ _e : Fin numEdges, Fin 1 × Bool)
        (localPort_valid : ∀ v p',
          let info := localPort v p'
          (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
        (tableOf : (ℕ → BitVec w) → ∀ v : Fin numPos,
          (Fin ν → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
        numPos ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        numEdges ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        (∀ v : Fin numPos, localDeg v ≤ 3) ∧
        (Function.Injective (fun vp : Σ v : Fin numPos, Fin (localDeg v) =>
          localPort vp.1 vp.2)) ∧
        (∀ e : Fin numEdges,
          shift e = (fun _ => false) ∨
          (∃ k : Fin ν, shift e = fun j => decide (j.1 ≤ k.1)) ∨
          (∃ q : Fin ν, shift e = fun j => decide (j = q))) ∧
        (∀ D v x a, tableOf D v x a = 0 ∨ tableOf D v x a = 1) ∧
        (∀ D₁ D₂ v x, R ≤ bitsToNat x → tableOf D₁ v x = tableOf D₂ v x) ∧
        (∀ D₁ D₂ v x, bitsToNat x < R → D₁ (bitsToNat x) = D₂ (bitsToNat x) →
          tableOf D₁ v x = tableOf D₂ v x) ∧
        (let nV := Nat.clog 2 (numPos + 1)
         let ℓ_tab := nV + ν + w + 3
         ∃ (g_tab : ℕ)
           (in1 in2 : Fin g_tab → ℕ)
           (hin1 : ∀ i : Fin g_tab, in1 i < ℓ_tab + 1 + i.1)
           (hin2 : ∀ i : Fin g_tab, in2 i < ℓ_tab + 1 + i.1)
           (gateFn : Fin g_tab → Bool → Bool → Bool)
           (tabOut : Fin (ℓ_tab + 1 + g_tab)),
           g_tab ≤ C₃ * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
           let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
             Fin.foldl g_tab
               (fun wv i =>
                 Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                   (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                             (wv ⟨in2 i, by have := hin2 i; omega⟩)))
               (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
           ∀ (D : ℕ → BitVec w) (v : Fin numPos) (x : Fin ν → Bool) (a : Fin 3 → Bool)
             (hv : localDeg v ≤ 3),
             let word : BitVec w := if bitsToNat x < R then D (bitsToNat x) else 0
             let inp : Fin ℓ_tab → Bool := fun j =>
               if h1 : j.1 < nV then Nat.testBit v.1 j.1
               else if h2 : j.1 < nV + ν then x ⟨j.1 - nV, by omega⟩
               else if h3 : j.1 < nV + ν + w then word.getLsbD (j.1 - (nV + ν))
               else a ⟨j.1 - (nV + ν + w), by omega⟩
             tableOf D v x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hv⟩) =
               if circEval inp tabOut then (1 : ZMod p) else 0) ∧
        (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
          ({ mu := ν
             numPos := numPos
             numEdges := numEdges
             src := src
             dst := dst
             shift := shift
             width := fun _ => 1
             localDeg := localDeg
             localPort := localPort
             localPort_valid := localPort_valid
             table := tableOf D } : MaskedNet (ZMod p)).value =
            ramAcceptCount p prog T D) :=
  SimpleOmega94.TraceNetworkCircuit.part2_circuit_proof
