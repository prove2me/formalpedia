-- Prove2me | solution 1 for SimpleOmega94.local_conc_step6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T20:03:24.174502+00:00
-- url     : https://prove2.me/submissions/5d34722a-16ec-481e-8c66-08e3ccf621c4

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_53.hex_ec.Thm_SimpleOmega94_local_conc_step5
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep6

/-! ## Section 1: Generic prefix-sum flattening equivalence `flatEquiv` -/

private def prefSum {N : ℕ} (f : Fin N → ℕ) (k : Fin N) : ℕ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin N => k'.1 < k.1), f k'

private lemma prefSum_add_lt {N : ℕ} (f : Fin N → ℕ) (k : Fin N) {j : ℕ} (hj : j < f k) :
    prefSum f k + j < ∑ k' : Fin N, f k' := by
  have hdisj : Disjoint (Finset.univ.filter fun k' : Fin N => k'.1 < k.1) {k} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hsub : (Finset.univ.filter fun k' : Fin N => k'.1 < k.1) ∪ {k} ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle : prefSum f k + f k ≤ ∑ k' : Fin N, f k' := by
    calc prefSum f k + f k
        = ∑ k' ∈ (Finset.univ.filter fun k' : Fin N => k'.1 < k.1) ∪ {k}, f k' := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]; rfl
      _ ≤ ∑ k' : Fin N, f k' := Finset.sum_le_sum_of_subset hsub
  omega

private lemma prefSum_mono_step {N : ℕ} (f : Fin N → ℕ) {k₁ k₂ : Fin N} (hlt : k₁.1 < k₂.1) :
    prefSum f k₁ + f k₁ ≤ prefSum f k₂ := by
  have hdisj : Disjoint (Finset.univ.filter fun k' : Fin N => k'.1 < k₁.1) {k₁} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hsub : (Finset.univ.filter fun k' : Fin N => k'.1 < k₁.1) ∪ {k₁} ⊆
      Finset.univ.filter fun k' : Fin N => k'.1 < k₂.1 := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx ⊢
    rcases hx with h | rfl <;> omega
  calc prefSum f k₁ + f k₁
      = ∑ k' ∈ (Finset.univ.filter fun k' : Fin N => k'.1 < k₁.1) ∪ {k₁}, f k' := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton]; rfl
    _ ≤ prefSum f k₂ := Finset.sum_le_sum_of_subset hsub

private lemma flatMap_inj {N : ℕ} (f : Fin N → ℕ) :
    Function.Injective (fun p : Σ k : Fin N, Fin (f k) =>
      (⟨prefSum f p.1 + p.2.1, prefSum_add_lt f p.1 p.2.2⟩ : Fin (∑ k : Fin N, f k))) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hv : prefSum f k₁ + j₁.1 = prefSum f k₂ + j₂.1 := by simpa using congrArg Fin.val h
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have := prefSum_mono_step f hlt; have := j₁.2; omega
  · have hk : k₁ = k₂ := Fin.ext heq; subst hk
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv)))
  · have := prefSum_mono_step f hgt; have := j₂.2; omega

private noncomputable def flatEquiv {N : ℕ} (f : Fin N → ℕ) :
    (Σ k : Fin N, Fin (f k)) ≃ Fin (∑ k : Fin N, f k) :=
  Equiv.ofBijective
    (fun p => ⟨prefSum f p.1 + p.2.1, prefSum_add_lt f p.1 p.2.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨flatMap_inj f, by simp [Fintype.card_sigma]⟩)

/-! ## Section 2: Part (6a) — Bulk + remainder factorization into local `locForm` and `locVertBulk` -/

private def part6a_nbrSet (numCols : ℕ) (myCol : Fin numCols) (nbrPres : Fin numCols → Bool) :
    Finset (Fin numCols) :=
  Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true

private def part6a_locNbrCol (g numCols : ℕ) (myCol : Fin numCols)
    (nbrPres : Fin numCols → Bool) (r : Fin g) : Option (Fin numCols) :=
  let S := part6a_nbrSet numCols myCol nbrPres
  if hr : r.1 < S.card then some (S.orderIsoOfFin rfl ⟨r.1, hr⟩).1 else none

private noncomputable def part6a_locQ (D g numCols : ℕ)
    (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
    (vPres : Fin (100 * D) → Bool) (vAnc : Fin (100 * D) → Bool)
    (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
    (s : Fin (1 + 100 * D + g)) : ℕ :=
  if hs0 : s.1 = 0 then
    if hanc : ∃ i : Fin (100 * D), vPres i = true ∧ vAnc i = true then
      let i0 := Classical.choose hanc
      ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i0 c' j
    else 0
  else if hs1 : s.1 < 1 + 100 * D then
    let i : Fin (100 * D) := ⟨s.1 - 1, by omega⟩
    if vPres i = true ∧ vAnc i = false then
      ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i c' j
    else 0
  else
    let r : Fin g := ⟨s.1 - (1 + 100 * D), by omega⟩
    match part6a_locNbrCol g numCols myCol nbrPres r with
    | none => 0
    | some c' =>
      ∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
        if vPres i = true then Q_loc i c' j else 0

private def cjEquiv (D numCols : ℕ) (hD : 1 ≤ D) :
    Fin numCols × Fin (100 * D) ≃ Fin (numCols * (100 * D)) where
  toFun p := ⟨p.1.1 * (100 * D) + p.2.1, by
    calc p.1.1 * (100 * D) + p.2.1 < p.1.1 * (100 * D) + (100 * D) := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * (100 * D) := by ring
      _ ≤ numCols * (100 * D) := Nat.mul_le_mul_right _ p.1.2⟩
  invFun k := (⟨k.1 / (100 * D), (Nat.div_lt_iff_lt_mul (by omega)).mpr k.2⟩,
               ⟨k.1 % (100 * D), Nat.mod_lt _ (by omega)⟩)
  left_inv p := Prod.ext
    (Fin.ext (by dsimp; rw [Nat.mul_comm p.1.1 _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.2, add_zero]))
    (Fin.ext (by dsimp; rw [Nat.mul_comm p.1.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
  right_inv k := Fin.ext (by dsimp; rw [Nat.mul_comm (k.1 / _) _, Nat.div_add_mod])

private def locPairEquiv (D : ℕ) (hD : 1 ≤ D) :
    Fin (100 * D) × Fin (100 * D) ≃ Fin ((100 * D) * (100 * D)) :=
  cjEquiv D (100 * D) hD

private def seamOrderedW (D numCols : ℕ) (hD : 1 ≤ D)
    (myCol c' : Fin numCols) (vPres : Fin (100 * D) → Bool)
    (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
    (ab : Fin ((100 * D) * (100 * D))) : ℕ :=
  let p := (locPairEquiv D hD).symm ab
  if myCol.1 < c'.1 then
    if vPres p.1 = true then Q_loc p.1 c' p.2 else 0
  else
    if vPres p.2 = true then Q_loc p.2 c' p.1 else 0

private lemma sum_seamOrderedW (D numCols : ℕ) (hD : 1 ≤ D)
    (myCol c' : Fin numCols) (vPres : Fin (100 * D) → Bool)
    (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) :
    (∑ ab : Fin ((100 * D) * (100 * D)), seamOrderedW D numCols hD myCol c' vPres Q_loc ab) =
    ∑ i : Fin (100 * D), ∑ j : Fin (100 * D), if vPres i = true then Q_loc i c' j else 0 := by
  rw [← Equiv.sum_comp (locPairEquiv D hD), Fintype.sum_prod_type]
  dsimp only [seamOrderedW]
  simp only [Equiv.symm_apply_apply]
  by_cases hlt : myCol.1 < c'.1
  · simp only [if_pos hlt]
  · simp only [if_neg hlt]; rw [Finset.sum_comm]

private lemma sum_cj_eq {D numCols : ℕ} (hD : 1 ≤ D) (f : Fin numCols → Fin (100 * D) → ℕ) :
    (∑ k : Fin (numCols * (100 * D)),
      f ((cjEquiv D numCols hD).symm k).1 ((cjEquiv D numCols hD).symm k).2) =
    ∑ c' : Fin numCols, ∑ j : Fin (100 * D), f c' j := by
  rw [← Equiv.sum_comp (cjEquiv D numCols hD), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

private noncomputable def part6a_locVertBulk (D numCols : ℕ) (hD : 1 ≤ D)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
    (myBW : Fin numCols → Fin (100 * D) → ℕ)
    (rawTable : (Fin myDeg → Bool) → K)
    (extBits : Fin myExtDeg → Bool)
    (remBits : Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool)
    (I_v : Fin R → StrictPart (hOfQ (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R))) : K :=
  let q_tot := ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R
  if hdec : ∀ sp : Fin R, ∃ bits : Fin q_tot → Bool, encOfQ q_tot bits = I_v sp then
    let bulkBits : Fin R → Fin q_tot → Bool := fun sp => Classical.choose (hdec sp)
    let fAll : Fin (numCols * (100 * D)) → ℕ := fun k =>
      let p := (cjEquiv D numCols hD).symm k; myBW p.1 p.2
    let fBulk : Fin (numCols * (100 * D)) → ℕ := fun k => fAll k / R
    let fRem : Fin (numCols * (100 * D)) → ℕ := fun k => fAll k % R
    let hBulkEq : (∑ k, fBulk k) = q_tot := sum_cj_eq hD (fun c' j => myBW c' j / R)
    let hRemEq : (∑ k, fRem k) = ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R :=
      sum_cj_eq hD (fun c' j => myBW c' j % R)
    rawTable fun p =>
      if hp : p.1 < myExtDeg then extBits ⟨p.1, hp⟩
      else if hint : p.1 - myExtDeg < ∑ k, fAll k then
        let kj := (flatEquiv fAll).symm ⟨p.1 - myExtDeg, hint⟩
        if hR : 0 < R ∧ kj.2.1 < (fAll kj.1 / R) * R then
          let sp : Fin R := ⟨kj.2.1 % R, Nat.mod_lt _ hR.1⟩
          let qj : Fin (fBulk kj.1) := ⟨kj.2.1 / R, (Nat.div_lt_iff_lt_mul hR.1).mpr hR.2⟩
          bulkBits sp (Fin.cast hBulkEq (flatEquiv fBulk ⟨kj.1, qj⟩))
        else if hR0 : 0 < R then
          let rj : Fin (fRem kj.1) := ⟨kj.2.1 - (fAll kj.1 / R) * R, by
            have h1 := kj.2.2
            have h2 : ¬ kj.2.1 < (fAll kj.1 / R) * R := fun h => hR ⟨hR0, h⟩
            have h3 := Nat.div_add_mod (fAll kj.1) R
            rw [Nat.mul_comm R] at h3
            change kj.2.1 - (fAll kj.1 / R) * R < fAll kj.1 % R; omega⟩
          remBits (Fin.cast hRemEq (flatEquiv fRem ⟨kj.1, rj⟩))
        else false
      else false
  else 0

private noncomputable def part6a_locForm (D g numCols : ℕ) (hD : 1 ≤ D)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K]
    (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
    (vPres : Fin (100 * D) → Bool) (vAnc : Fin (100 * D) → Bool)
    (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
    (I_cell : ∀ s : Fin (1 + 100 * D + g),
      StrictPart (hOfQ (part6a_locQ D g numCols myCol nbrPres vPres vAnc Q_loc s))) : K :=
  let qAt := part6a_locQ D g numCols myCol nbrPres vPres vAnc Q_loc
  if hdec : ∀ s : Fin (1 + 100 * D + g), ∃ bits : Fin (qAt s) → Bool, encOfQ (qAt s) bits = I_cell s then
    let bitsAt : ∀ s : Fin (1 + 100 * D + g), Fin (qAt s) → Bool := fun s => Classical.choose (hdec s)
    let fV (i : Fin (100 * D)) : Fin (numCols * (100 * D)) → ℕ := fun k =>
      let p := (cjEquiv D numCols hD).symm k; Q_loc i p.1 p.2
    let hV_sum (i : Fin (100 * D)) : (∑ k, fV i k) = ∑ c', ∑ j, Q_loc i c' j :=
      sum_cj_eq hD (fun c' j => Q_loc i c' j)
    let vBit (i : Fin (100 * D)) (c' : Fin numCols) (j : Fin (100 * D))
        (hk : ℕ) (hlt : hk < Q_loc i c' j) : Bool :=
      let k := cjEquiv D numCols hD (c', j)
      have hfk : fV i k = Q_loc i c' j := by dsimp only [fV]; rw [Equiv.symm_apply_apply]
      let flatPos : Fin (∑ c', ∑ j, Q_loc i c' j) :=
        Fin.cast (hV_sum i) (flatEquiv (fV i) ⟨k, ⟨hk, hfk.symm ▸ hlt⟩⟩)
      if hi : vPres i = true ∧ vAnc i = false then
        bitsAt ⟨1 + i.1, by omega⟩ (Fin.cast (by
          dsimp only [qAt, part6a_locQ]
          have h1 : (1 + i.1 : ℕ) ≠ 0 := by omega
          have h2 : 1 + i.1 < 1 + 100 * D := by omega
          rw [dif_neg h1, dif_pos h2]
          have hsub : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
          rw [hsub, if_pos hi]) flatPos)
      else if hanc : ∃ i0 : Fin (100 * D), vPres i0 = true ∧ vAnc i0 = true then
        if heq : i = Classical.choose hanc then
          bitsAt ⟨0, by omega⟩ (Fin.cast (by
            dsimp only [qAt, part6a_locQ]
            rw [dif_pos rfl, dif_pos hanc, heq]) flatPos)
        else false
      else false
    let okIntra : Prop :=
      ∀ (i₁ i₂ : Fin (100 * D)) (k : ℕ) (h1 : k < Q_loc i₁ myCol i₂) (h2 : k < Q_loc i₂ myCol i₁),
        vPres i₁ = true → vPres i₂ = true →
        vBit i₁ myCol i₂ k h1 = vBit i₂ myCol i₁ k h2
    let okSeam : Prop :=
      ∀ (r : Fin g) (c' : Fin numCols) (hr : part6a_locNbrCol g numCols myCol nbrPres r = some c')
        (i j : Fin (100 * D)) (hi : vPres i = true) (k : ℕ) (hk : k < Q_loc i c' j),
        let fS := seamOrderedW D numCols hD myCol c' vPres Q_loc
        let ab : Fin ((100 * D) * (100 * D)) :=
          if myCol.1 < c'.1 then locPairEquiv D hD (i, j) else locPairEquiv D hD (j, i)
        have hfab : fS ab = Q_loc i c' j := by
          dsimp only [fS, seamOrderedW, ab]
          by_cases hlt : myCol.1 < c'.1
          · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply, if_pos hi]
          · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply, if_pos hi]
        have hS_sum : (∑ x, fS x) = qAt ⟨1 + 100 * D + r.1, by omega⟩ := by
          rw [sum_seamOrderedW]
          dsimp only [qAt, part6a_locQ]
          have h1 : (1 + 100 * D + r.1 : ℕ) ≠ 0 := by omega
          have h2 : ¬ 1 + 100 * D + r.1 < 1 + 100 * D := by omega
          rw [dif_neg h1, dif_neg h2]
          have hr' : (⟨1 + 100 * D + r.1 - (1 + 100 * D), by omega⟩ : Fin g) = r := Fin.ext (by dsimp; omega)
          rw [hr', hr]
        vBit i c' j k hk =
          bitsAt ⟨1 + 100 * D + r.1, by omega⟩ (Fin.cast hS_sum (flatEquiv fS ⟨ab, ⟨k, hfab.symm ▸ hk⟩⟩))
    if okIntra ∧ okSeam then 1 else 0
  else 0

private lemma part6a_local_props (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g)
    (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
    (vPres : Fin (100 * D) → Bool) (vAnc : Fin (100 * D) → Bool)
    (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) :
    (∀ r₁ r₂ : Fin g, part6a_locNbrCol g numCols myCol nbrPres r₁ =
        part6a_locNbrCol g numCols myCol nbrPres r₂ →
      part6a_locNbrCol g numCols myCol nbrPres r₁ ≠ none → r₁ = r₂) ∧
    (∀ r : Fin g, ∀ c', part6a_locNbrCol g numCols myCol nbrPres r = some c' →
      c' ≠ myCol ∧ nbrPres c' = true) ∧
    ((Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
      ∀ c' : Fin numCols, c' ≠ myCol → nbrPres c' = true →
        ∃ r : Fin g, part6a_locNbrCol g numCols myCol nbrPres r = some c') ∧
    (∀ r : Fin g, part6a_locNbrCol g numCols myCol nbrPres r = none →
      part6a_locQ D g numCols myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ = 0) ∧
    (∀ r : Fin g, ∀ c', part6a_locNbrCol g numCols myCol nbrPres r = some c' →
      part6a_locQ D g numCols myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ =
        ∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
          if vPres i = true then Q_loc i c' j else 0) ∧
    (∀ i : Fin (100 * D),
      part6a_locQ D g numCols myCol nbrPres vPres vAnc Q_loc ⟨1 + i.1, by omega⟩ =
        if vPres i = true ∧ vAnc i = false then
          ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i c' j
        else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ heq hne
    unfold part6a_locNbrCol at heq hne; dsimp only at heq hne
    split_ifs at heq hne with h1 h2
    · have hval := Option.some.inj heq
      have hfin := ((part6a_nbrSet numCols myCol nbrPres).orderIsoOfFin rfl).injective (Subtype.ext hval)
      exact Fin.ext (congrArg (Fin.val : Fin (part6a_nbrSet numCols myCol nbrPres).card → ℕ) hfin)
    · exact (hne rfl).elim
  · intro r c' hr
    unfold part6a_locNbrCol at hr; dsimp only at hr
    split_ifs at hr with h1
    · cases hr
      exact (Finset.mem_filter.mp ((part6a_nbrSet numCols myCol nbrPres).orderIsoOfFin rfl ⟨r.1, h1⟩).2).2
  · intro hcard c' hne hpres
    have hmem : c' ∈ part6a_nbrSet numCols myCol nbrPres :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpres⟩
    let idx := ((part6a_nbrSet numCols myCol nbrPres).orderIsoOfFin rfl).symm ⟨c', hmem⟩
    have hlt : idx.1 < g := lt_of_lt_of_le idx.2 hcard
    refine ⟨⟨idx.1, hlt⟩, ?_⟩
    unfold part6a_locNbrCol; dsimp only; rw [dif_pos idx.2]
    congr 1; exact congrArg Subtype.val (((part6a_nbrSet numCols myCol nbrPres).orderIsoOfFin rfl).apply_symm_apply ⟨c', hmem⟩)
  · intro r hr
    unfold part6a_locQ; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega)]
    have hr' : (⟨1 + 100 * D + r.1 - (1 + 100 * D), by omega⟩ : Fin g) = r := Fin.ext (by dsimp; omega)
    rw [hr', hr]
  · intro r c' hr
    unfold part6a_locQ; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega)]
    have hr' : (⟨1 + 100 * D + r.1 - (1 + 100 * D), by omega⟩ : Fin g) = r := Fin.ext (by dsimp; omega)
    rw [hr', hr]
  · intro i
    unfold part6a_locQ; dsimp only
    rw [dif_neg (by omega), dif_pos (by omega)]
    have hi' : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
    rw [hi']

/-- Helper: exact bijection `Fin numIntEdges ≃ Σ (v < u), Fin (inBundleW v u)`. -/
private lemma part6a_edge_equiv {D numCols numHost numVerts numIntEdges nExt : ℕ} (hD : 1 ≤ D)
    (adj : Fin numHost → Fin numHost → Bool)
    (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hIntPos : ∀ e : Fin numIntEdges,
      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (extDeg : Fin numVerts → ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (hdeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (hext_iff : ∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b)
    (hcanon : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW u v') + j ∧
        wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) :
    let PairIdx := { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 }
    let EdgeIdx := Σ p : PairIdx, Fin (inBundleW p.1.1 p.1.2)
    ∃ (eEquiv : Fin numIntEdges ≃ EdgeIdx),
      ∀ (v u : Fin numVerts) (j : ℕ) (hj : j < inBundleW v u) (pv : Fin (deg v)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j →
        ∃ e : Fin numIntEdges, wire v pv = Sum.inl e ∧
          ((hvu : v.1 < u.1) → eEquiv e = ⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩) ∧
          ((huv : u.1 < v.1) → eEquiv e = ⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩) := by
  intro PairIdx EdgeIdx
  have hkey_inj : ∀ (v u₁ u₂ : Fin numVerts),
      0 < inBundleW v u₁ → 0 < inBundleW v u₂ →
      (col (hostOf u₁)).1 * (100 * D) + (locIdx u₁).1 =
      (col (hostOf u₂)).1 * (100 * D) + (locIdx u₂).1 → u₁ = u₂ := by
    intro v u₁ u₂ h1 h2 heq
    have hmod : (locIdx u₁).1 = (locIdx u₂).1 := by
      have hm1 := Nat.mul_add_mod (100 * D) (col (hostOf u₁)).1 (locIdx u₁).1
      have hm2 := Nat.mul_add_mod (100 * D) (col (hostOf u₂)).1 (locIdx u₂).1
      rw [Nat.mul_comm (100 * D)] at hm1 hm2
      have := congrArg (· % (100 * D)) heq
      rw [hm1, hm2, Nat.mod_eq_of_lt (locIdx u₁).2, Nat.mod_eq_of_lt (locIdx u₂).2] at this
      exact this
    have hcol_eq : col (hostOf u₁) = col (hostOf u₂) := by
      apply Fin.ext
      have := congrArg (· / (100 * D)) heq
      have hd1 : ((col (hostOf u₁)).1 * (100 * D) + (locIdx u₁).1) / (100 * D) = (col (hostOf u₁)).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (locIdx u₁).2, add_zero]
      have hd2 : ((col (hostOf u₂)).1 * (100 * D) + (locIdx u₂).1) / (100 * D) = (col (hostOf u₂)).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (locIdx u₂).2, add_zero]
      rw [hd1, hd2] at this; exact this
    have hhost : hostOf u₁ = hostOf u₂ := by
      by_contra hne
      have ha1 := hbw_adj v u₁ h1; have ha2 := hbw_adj v u₂ h2
      rcases ha1 with h1' | h1' <;> rcases ha2 with h2' | h2'
      · exact hne (h1'.symm.trans h2')
      · exact hcol _ _ hne (Or.inl (h1' ▸ h2')) hcol_eq
      · exact hcol _ _ hne (Or.inl (hadj_symm _ _ ▸ (h2' ▸ h1'))) hcol_eq
      · exact hcol _ _ hne (Or.inr ⟨hostOf v, hadj_symm _ _ ▸ h1', h2'⟩) hcol_eq
    exact hloc_inj u₁ u₂ hhost (Fin.ext hmod)
  have hport_uniq : ∀ (v u₁ u₂ : Fin numVerts) (j₁ j₂ : ℕ),
      j₁ < inBundleW v u₁ → j₂ < inBundleW v u₂ →
      extDeg v +
        (∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u₁)).1 * (100 * D) + (locIdx u₁).1), inBundleW v u') + j₁ =
      extDeg v +
        (∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u₂)).1 * (100 * D) + (locIdx u₂).1), inBundleW v u') + j₂ →
      u₁ = u₂ ∧ j₁ = j₂ := by
    intro v u₁ u₂ j₁ j₂ hj₁ hj₂ heq
    let key (u : Fin numVerts) : ℕ := (col (hostOf u)).1 * (100 * D) + (locIdx u).1
    have hstep : ∀ a b : Fin numVerts, key a < key b →
        (∑ u' ∈ Finset.univ.filter (fun u' => key u' < key a), inBundleW v u') + inBundleW v a ≤
        ∑ u' ∈ Finset.univ.filter (fun u' => key u' < key b), inBundleW v u' := fun a b hlt => by
      have hdisj : Disjoint (Finset.univ.filter fun u' => key u' < key a) {a} := by
        rw [Finset.disjoint_singleton_right]; simp
      have hsub : (Finset.univ.filter fun u' => key u' < key a) ∪ {a} ⊆
          Finset.univ.filter fun u' => key u' < key b := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx ⊢
        rcases hx with h | rfl <;> omega
      rw [← Finset.sum_singleton (f := fun u' => inBundleW v u') a, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset hsub
    rcases lt_trichotomy (key u₁) (key u₂) with hlt | hkeq | hgt
    · have := hstep u₁ u₂ hlt; dsimp only [key] at this; omega
    · have hu : u₁ = u₂ := hkey_inj v u₁ u₂ (by omega) (by omega) hkeq
      subst hu; exact ⟨rfl, by omega⟩
    · have := hstep u₂ u₁ hgt; dsimp only [key] at this; omega
  have hport_lt : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      (∑ u' ∈ Finset.univ.filter (fun u' =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
        (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + j <
      ∑ u' : Fin numVerts, inBundleW v u' := by
    intro v u j hj
    have hdisj : Disjoint (Finset.univ.filter fun u' =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
        (col (hostOf u)).1 * (100 * D) + (locIdx u).1) {u} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hle : (∑ u' ∈ Finset.univ.filter (fun u' =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
        (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + inBundleW v u ≤
        ∑ u' : Fin numVerts, inBundleW v u' := by
      rw [← Finset.sum_singleton (f := fun u' => inBundleW v u') u, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hport_cover : ∀ (v : Fin numVerts) (p : Fin (deg v)), extDeg v ≤ p.1 →
      ∃ (u : Fin numVerts) (j : ℕ), j < inBundleW v u ∧
        p.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j := by
    intro v p hp
    let f : (Σ u : Fin numVerts, Fin (inBundleW v u)) → Fin (∑ u : Fin numVerts, inBundleW v u) :=
      fun ⟨u, j⟩ => ⟨(∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + j.1, hport_lt v u j.1 j.2⟩
    have hfinj : Function.Injective f := by
      rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
      have hv := congrArg Fin.val h; dsimp only [f] at hv
      have ⟨hu, hj⟩ := hport_uniq v u₁ u₂ j₁.1 j₂.1 j₁.2 j₂.2 (by omega)
      subst hu; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [Fintype.card_sigma]⟩
    have hsub : p.1 - extDeg v < ∑ u : Fin numVerts, inBundleW v u := by
      have := p.2; have := hdeg v; omega
    obtain ⟨⟨u, j⟩, hfj⟩ := hbij.2 ⟨p.1 - extDeg v, hsub⟩
    refine ⟨u, j.1, j.2, ?_⟩
    have := congrArg Fin.val hfj; dsimp only [f] at this; omega
  let toEdge : EdgeIdx → Fin numIntEdges := fun ⟨⟨(v, u), _⟩, j⟩ =>
    (hcanon v u j.1 j.2).choose
  have hto_spec : ∀ (v u : Fin numVerts) (hvu : v.1 < u.1) (j : Fin (inBundleW v u)),
      ∃ (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + j.1 ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1), inBundleW u v') + j.1 ∧
        wire v pv = Sum.inl (toEdge ⟨⟨(v, u), hvu⟩, j⟩) ∧
        wire u pu = Sum.inl (toEdge ⟨⟨(v, u), hvu⟩, j⟩) := fun v u hvu j =>
    (hcanon v u j.1 j.2).choose_spec
  have hto_inj : Function.Injective toEdge := by
    rintro ⟨⟨⟨v₁, u₁⟩, h₁⟩, j₁⟩ ⟨⟨⟨v₂, u₂⟩, h₂⟩, j₂⟩ heq
    set e := toEdge ⟨⟨(v₁, u₁), h₁⟩, j₁⟩
    obtain ⟨pv₁, pu₁, hpv₁, hpu₁, hwv₁, hwu₁⟩ := hto_spec v₁ u₁ h₁ j₁
    obtain ⟨pv₂, pu₂, hpv₂, hpu₂, hwv₂, hwu₂⟩ := hto_spec v₂ u₂ h₂ j₂
    rw [← heq] at hwv₂ hwu₂
    let S_e := Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e
    have hmem_v1 : (⟨v₁, pv₁⟩ : Σ v, Fin (deg v)) ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv₁⟩
    have hmem_u1 : (⟨u₁, pu₁⟩ : Σ v, Fin (deg v)) ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu₁⟩
    have hmem_v2 : (⟨v₂, pv₂⟩ : Σ v, Fin (deg v)) ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv₂⟩
    have hmem_u2 : (⟨u₂, pu₂⟩ : Σ v, Fin (deg v)) ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu₂⟩
    have hne1 : (⟨v₁, pv₁⟩ : Σ v, Fin (deg v)) ≠ ⟨u₁, pu₁⟩ := fun h => by
      have hvf : v₁ = u₁ := congrArg Sigma.fst h
      have h1' : v₁.1 < u₁.1 := h₁; rw [hvf] at h1'; exact lt_irrefl _ h1'
    have hsub1 : ({⟨v₁, pv₁⟩, ⟨u₁, pu₁⟩} : Finset (Σ v, Fin (deg v))) ⊆ S_e := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({⟨v₁, pv₁⟩, ⟨u₁, pu₁⟩} : Finset (Σ v, Fin (deg v))).card = 2 := Finset.card_pair hne1
    have hSe_eq : S_e = {⟨v₁, pv₁⟩, ⟨u₁, pu₁⟩} :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard_eq]; exact hInt e)).symm
    have hv2_in : (⟨v₂, pv₂⟩ : Σ v, Fin (deg v)) = ⟨v₁, pv₁⟩ ∨ (⟨v₂, pv₂⟩ : Σ v, Fin (deg v)) = ⟨u₁, pu₁⟩ := by
      have := hSe_eq ▸ hmem_v2; simpa using this
    have hu2_in : (⟨u₂, pu₂⟩ : Σ v, Fin (deg v)) = ⟨v₁, pv₁⟩ ∨ (⟨u₂, pu₂⟩ : Σ v, Fin (deg v)) = ⟨u₁, pu₁⟩ := by
      have := hSe_eq ▸ hmem_u2; simpa using this
    have h1_lt : v₁.1 < u₁.1 := h₁
    have h2_lt : v₂.1 < u₂.1 := h₂
    have hpair_eq : v₂ = v₁ ∧ u₂ = u₁ ∧ pv₂.1 = pv₁.1 := by
      rcases hv2_in with hvv | hvu <;> rcases hu2_in with huv | huu
      · have h1' : v₂ = v₁ := congrArg Sigma.fst hvv
        have h2' : u₂ = v₁ := congrArg Sigma.fst huv
        rw [h1', h2'] at h2_lt; exact (lt_irrefl _ h2_lt).elim
      · have h1' : v₂ = v₁ := congrArg Sigma.fst hvv
        have h2' : u₂ = u₁ := congrArg Sigma.fst huu
        subst v₂; subst u₂
        have hp' : pv₂ = pv₁ := eq_of_heq (Sigma.mk.inj hvv).2
        exact ⟨rfl, rfl, congrArg Fin.val hp'⟩
      · have h1' : v₂ = u₁ := congrArg Sigma.fst hvu
        have h2' : u₂ = v₁ := congrArg Sigma.fst huv
        rw [h1', h2'] at h2_lt; omega
      · have h1' : v₂ = u₁ := congrArg Sigma.fst hvu
        have h2' : u₂ = u₁ := congrArg Sigma.fst huu
        rw [h1', h2'] at h2_lt; exact (lt_irrefl _ h2_lt).elim
    obtain ⟨rfl, rfl, hpv_eq⟩ := hpair_eq
    have ⟨_, hj_eq⟩ := hport_uniq v₂ u₂ u₂ j₂.1 j₁.1 j₂.2 j₁.2 (by omega)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq.symm))
  have hto_surj : Function.Surjective toEdge := by
    intro e
    have hpos := hIntPos e
    obtain ⟨⟨v, p⟩, hmem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e).card)
    have hwe : wire v p = Sum.inl e := (Finset.mem_filter.mp hmem).2
    have hge : extDeg v ≤ p.1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨b, hb⟩ := (hext_iff v p).mp hlt
      rw [hwe] at hb; cases hb
    obtain ⟨u, j, hj, hp_eq⟩ := hport_cover v p hge
    have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hj; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
    · refine ⟨⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩, ?_⟩
      obtain ⟨pv', _, hpv', _, hwv', _⟩ := hto_spec v u hvu ⟨j, hj⟩
      have hp' : pv' = p := Fin.ext (hpv'.trans hp_eq.symm)
      rw [hp', hwe] at hwv'; exact (Sum.inl.inj hwv').symm
    · refine ⟨⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩, ?_⟩
      obtain ⟨_, pu', _, hpu', _, hwu'⟩ := hto_spec u v huv ⟨j, hbw_symm v u ▸ hj⟩
      have hp' : pu' = p := Fin.ext (hpu'.trans hp_eq.symm)
      rw [hp', hwe] at hwu'; exact (Sum.inl.inj hwu').symm
  let eEquiv : Fin numIntEdges ≃ EdgeIdx := (Equiv.ofBijective toEdge ⟨hto_inj, hto_surj⟩).symm
  refine ⟨eEquiv, fun v u j hj pv hpv => ?_⟩
  have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hj; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
  · refine ⟨toEdge ⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩, ?_, ?_, fun h => by omega⟩
    · obtain ⟨pv', _, hpv', _, hwv', _⟩ := hto_spec v u hvu ⟨j, hj⟩
      have hp' : pv' = pv := Fin.ext (hpv'.trans hpv.symm)
      rw [← hp']; exact hwv'
    · intro hvu'
      have harg : (⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩ : EdgeIdx) = ⟨⟨(v, u), hvu'⟩, ⟨j, hj⟩⟩ := rfl
      rw [← harg]; dsimp only [eEquiv]
      exact (Equiv.ofBijective toEdge ⟨hto_inj, hto_surj⟩).symm_apply_apply (⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩ : EdgeIdx)
  · refine ⟨toEdge ⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩, ?_, fun h => by omega, ?_⟩
    · obtain ⟨_, pu', _, hpu', _, hwu'⟩ := hto_spec u v huv ⟨j, hbw_symm v u ▸ hj⟩
      have hp' : pu' = pv := Fin.ext (hpu'.trans hpv.symm)
      rw [← hp']; exact hwu'
    · intro huv'
      have harg : (⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩ : EdgeIdx) =
          ⟨⟨(u, v), huv'⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩ := rfl
      rw [← harg]; dsimp only [eEquiv]
      exact (Equiv.ofBijective toEdge ⟨hto_inj, hto_surj⟩).symm_apply_apply (⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩ : EdgeIdx)

/-- Helper: `∑_{c', j} f (bwLoc v c' j) = ∑_u f (inBundleW v u)` when `f 0 = 0`. -/
private lemma sum_bwLoc_eq {D numCols numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (v : Fin numVerts) (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
        (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
    let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
      @dite _ (∃ u : Fin numVerts, hostOf u = h ∧ locIdx u = i)
        (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
    let bwLoc (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match nbrOf (hostOf v) c with
      | some h' => match vertAt h' j with | some u => inBundleW v u | none => 0
      | none => 0
    (∑ c : Fin numCols, ∑ j : Fin (100 * D), f (bwLoc c j)) =
    ∑ u : Fin numVerts, f (inBundleW v u) := by
  intro nbrOf vertAt bwLoc
  have hnbr_uniq : ∀ h h₁ h₂, (h₁ = h ∨ adj h h₁ = true) → (h₂ = h ∨ adj h h₂ = true) →
      col h₁ = col h₂ → h₁ = h₂ := by
    intro h h₁ h₂ ha1 ha2 hc
    by_contra hne
    rcases ha1 with rfl | h1 <;> rcases ha2 with rfl | h2
    · exact hne rfl
    · exact hcol _ _ hne (Or.inl h2) hc
    · exact hcol _ _ hne (Or.inl (hadj_symm _ _ ▸ h1)) hc
    · exact hcol _ _ hne (Or.inr ⟨h, hadj_symm _ _ ▸ h1, h2⟩) hc
  have hnbr_of : ∀ h' : Fin numHost, (h' = hostOf v ∨ adj (hostOf v) h' = true) →
      nbrOf (hostOf v) (col h') = some h' := fun h' hh' => by
    have hex : ∃ x : Fin numHost, (x = hostOf v ∨ adj (hostOf v) x = true) ∧ col x = col h' := ⟨h', hh', rfl⟩
    dsimp only [nbrOf]; rw [dif_pos hex]
    congr 1; exact hnbr_uniq (hostOf v) _ h' (Classical.choose_spec hex).1 hh' (Classical.choose_spec hex).2
  have hvert_of : ∀ u : Fin numVerts, vertAt (hostOf u) (locIdx u) = some u := fun u => by
    dsimp only [vertAt]; rw [dif_pos ⟨u, rfl, rfl⟩]
    congr 1
    have hsp := Classical.choose_spec (⟨u, rfl, rfl⟩ : ∃ x, hostOf x = hostOf u ∧ locIdx x = locIdx u)
    exact hloc_inj _ u hsp.1 hsp.2
  rw [← Fintype.sum_prod_type (f := fun p : Fin numCols × Fin (100 * D) => f (bwLoc p.1 p.2))]
  let S_v := Finset.univ.filter fun u : Fin numVerts => 0 < inBundleW v u
  have hR : (∑ u : Fin numVerts, f (inBundleW v u)) = ∑ u ∈ S_v, f (inBundleW v u) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
    simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
    rw [hnot, hf0]
  rw [hR]
  let φ : Fin numVerts → Fin numCols × Fin (100 * D) := fun u => (col (hostOf u), locIdx u)
  have hφ_inj : ∀ u₁ ∈ S_v, ∀ u₂ ∈ S_v, φ u₁ = φ u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
    have hc : col (hostOf u₁) = col (hostOf u₂) := congrArg Prod.fst heq
    have hl : locIdx u₁ = locIdx u₂ := congrArg Prod.snd heq
    have hh : hostOf u₁ = hostOf u₂ := hnbr_uniq (hostOf v) _ _
      (by rcases hbw_adj v u₁ h1 with h | h; exact Or.inl h.symm; exact Or.inr h)
      (by rcases hbw_adj v u₂ h2 with h | h; exact Or.inl h.symm; exact Or.inr h) hc
    exact hloc_inj u₁ u₂ hh hl
  rw [← Finset.sum_subset (Finset.subset_univ (S_v.image φ))]
  · rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hpos := (Finset.mem_filter.mp hu).2
    have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hpos with h | h; exact Or.inl h.symm; exact Or.inr h
    dsimp only [bwLoc, φ]; simp only [hnbr_of (hostOf u) hadj_u, hvert_of u]
  · intro cj _ hnot
    dsimp only [bwLoc]
    cases h1 : nbrOf (hostOf v) cj.1 with
    | none => exact hf0
    | some h' =>
      dsimp only
      cases h2 : vertAt h' cj.2 with
      | none => exact hf0
      | some u =>
        dsimp only
        by_cases hpos : 0 < inBundleW v u
        · exfalso; apply hnot
          have hh' : (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = cj.1 := by
            dsimp only [nbrOf] at h1
            by_cases hex : ∃ h', (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = cj.1
            · rw [dif_pos hex] at h1; cases h1; exact Classical.choose_spec hex
            · rw [dif_neg hex] at h1; cases h1
          have hu' : hostOf u = h' ∧ locIdx u = cj.2 := by
            dsimp only [vertAt] at h2
            by_cases hex : ∃ u, hostOf u = h' ∧ locIdx u = cj.2
            · rw [dif_pos hex] at h2; cases h2; exact Classical.choose_spec hex
            · rw [dif_neg hex] at h2; cases h2
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩,
            Prod.ext (by dsimp only [φ]; rw [hu'.1, hh'.2]) hu'.2⟩
        · have h0 : inBundleW v u = 0 := by omega
          rw [h0, hf0]

section Part6aFactor

private noncomputable abbrev p6a_nbrOf {numCols numHost : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
  @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
    (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)

private noncomputable abbrev p6a_vertAt {D numHost numVerts : ℕ}
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
  @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
    (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)

private noncomputable abbrev p6a_nbrPres {numCols numHost : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (h : Fin numHost) (c : Fin numCols) : Bool :=
  (p6a_nbrOf adj col h c).isSome

private noncomputable abbrev p6a_vPres {D numHost numVerts : ℕ}
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
  (p6a_vertAt hostOf locIdx h i).isSome

private noncomputable abbrev p6a_vAnc {D numHost numVerts : ℕ}
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
  match p6a_vertAt hostOf locIdx h i with | none => false | some v => isAnchor v

private noncomputable abbrev p6a_bwLoc {D numCols numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (v : Fin numVerts) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
  match p6a_nbrOf adj col (hostOf v) c with
  | some h' => match p6a_vertAt hostOf locIdx h' j with | some u => inBundleW v u | none => 0
  | none => 0

private noncomputable abbrev p6a_Q_loc {D numCols numHost numVerts : ℕ}
    (R : ℕ) (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (h : Fin numHost) (i : Fin (100 * D)) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
  match p6a_vertAt hostOf locIdx h i with
  | some v => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R
  | none => 0

private noncomputable abbrev p6a_qV {D numCols numHost numVerts : ℕ}
    (R : ℕ) (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ) (v : Fin numVerts) : ℕ :=
  ∑ c : Fin numCols, ∑ j : Fin (100 * D), p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R

private noncomputable abbrev p6a_remV {D numCols numHost numVerts : ℕ}
    (R : ℕ) (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ) (v : Fin numVerts) : ℕ :=
  ∑ c : Fin numCols, ∑ j : Fin (100 * D), p6a_bwLoc adj col hostOf locIdx inBundleW v c j % R

private abbrev p6a_SeamIdx {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool) :=
  { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }

private abbrev p6a_qSeam {numHost numVerts : ℕ} (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hostOf : Fin numVerts → Fin numHost)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ) (e : p6a_SeamIdx adj) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
    ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u / R

private abbrev p6a_PairIdx (numVerts : ℕ) :=
  { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 }

private abbrev p6a_RemIdx {numVerts : ℕ} (R : ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ) :=
  Σ p : p6a_PairIdx numVerts, Fin (inBundleW p.1.1 p.1.2 % R)

private abbrev p6a_BulkSlot {numVerts : ℕ} (R : ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ) :=
  Σ p : p6a_PairIdx numVerts, Fin (inBundleW p.1.1 p.1.2 / R)

private lemma p6a_nbr_uniq {numCols numHost : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (h h₁ h₂ : Fin numHost) (ha1 : h₁ = h ∨ adj h h₁ = true) (ha2 : h₂ = h ∨ adj h h₂ = true)
    (hc : col h₁ = col h₂) : h₁ = h₂ := by
  by_contra hne
  rcases ha1 with rfl | h1 <;> rcases ha2 with rfl | h2
  · exact hne rfl
  · exact hcol _ _ hne (Or.inl h2) hc
  · exact hcol _ _ hne (Or.inl (hadj_symm _ _ ▸ h1)) hc
  · exact hcol _ _ hne (Or.inr ⟨h, hadj_symm _ _ ▸ h1, h2⟩) hc

private lemma p6a_nbrOf_eq {numCols numHost : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (h h' : Fin numHost) (hh' : h' = h ∨ adj h h' = true) :
    p6a_nbrOf adj col h (col h') = some h' := by
  have hex : ∃ x : Fin numHost, (x = h ∨ adj h x = true) ∧ col x = col h' := ⟨h', hh', rfl⟩
  dsimp only [p6a_nbrOf]; rw [dif_pos hex]
  congr 1; exact p6a_nbr_uniq adj hadj_symm col hcol h _ h' (Classical.choose_spec hex).1 hh' (Classical.choose_spec hex).2

private lemma p6a_nbrOf_some {numCols numHost : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (h : Fin numHost) (c : Fin numCols) (h' : Fin numHost)
    (hh : p6a_nbrOf adj col h c = some h') : (h' = h ∨ adj h h' = true) ∧ col h' = c := by
  dsimp only [p6a_nbrOf] at hh
  by_cases hex : ∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c
  · rw [dif_pos hex] at hh; cases hh; exact Classical.choose_spec hex
  · rw [dif_neg hex] at hh; cases hh

private lemma p6a_vertAt_eq {D numHost numVerts : ℕ}
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (u : Fin numVerts) : p6a_vertAt hostOf locIdx (hostOf u) (locIdx u) = some u := by
  dsimp only [p6a_vertAt]; rw [dif_pos ⟨u, rfl, rfl⟩]
  congr 1
  have hsp := Classical.choose_spec (⟨u, rfl, rfl⟩ : ∃ x, hostOf x = hostOf u ∧ locIdx x = locIdx u)
  exact hloc_inj _ u hsp.1 hsp.2

private lemma p6a_vertAt_some {D numHost numVerts : ℕ}
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (h : Fin numHost) (i : Fin (100 * D)) (v : Fin numVerts)
    (hv : p6a_vertAt hostOf locIdx h i = some v) : hostOf v = h ∧ locIdx v = i := by
  dsimp only [p6a_vertAt] at hv
  by_cases hex : ∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i
  · rw [dif_pos hex] at hv; cases hv; exact Classical.choose_spec hex
  · rw [dif_neg hex] at hv; cases hv

private lemma p6a_seam_sum {D numCols numHost numVerts : ℕ} (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (h h' : Fin numHost) (hadj : adj h h' = true) :
    (∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
      if p6a_vPres hostOf locIdx h i = true then p6a_Q_loc R adj col hostOf locIdx inBundleW h i (col h') j else 0) =
    ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h),
      ∑ u ∈ Finset.univ.filter (fun u => hostOf u = h'), inBundleW v u / R := by
  have h1 : (∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
      if p6a_vPres hostOf locIdx h i = true then p6a_Q_loc R adj col hostOf locIdx inBundleW h i (col h') j else 0) =
      ∑ i : Fin (100 * D), match p6a_vertAt hostOf locIdx h i with
        | none => 0
        | some v => ∑ j : Fin (100 * D), match p6a_vertAt hostOf locIdx h' j with
            | none => 0 | some u => inBundleW v u / R := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hvi : p6a_vertAt hostOf locIdx h i with
    | none => simp [p6a_vPres, hvi]
    | some v =>
      have hv_sp := p6a_vertAt_some hostOf locIdx h i v hvi
      simp only [p6a_vPres, hvi, Option.isSome_some, ite_true, p6a_Q_loc, p6a_bwLoc, hv_sp.1,
        p6a_nbrOf_eq adj hadj_symm col hcol h h' (Or.inr hadj)]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases p6a_vertAt hostOf locIdx h' j <;> simp [Nat.zero_div]
  rw [h1]
  have hsum_vert : ∀ (h0 : Fin numHost) (F : Fin numVerts → ℕ),
      (∑ i : Fin (100 * D), match p6a_vertAt hostOf locIdx h0 i with | none => 0 | some v => F v) =
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h0), F v := fun h0 F => by
    let S0 := Finset.univ.filter fun v : Fin numVerts => hostOf v = h0
    rw [← Finset.sum_subset (Finset.subset_univ (S0.image locIdx))]
    · rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ hl =>
        hloc_inj v₁ v₂ ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) hl)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hh := (Finset.mem_filter.mp hv).2
      rw [← hh, p6a_vertAt_eq hostOf locIdx hloc_inj v]
    · intro i _ hnot
      cases hvi : p6a_vertAt hostOf locIdx h0 i with
      | none => rfl
      | some v =>
        exfalso; apply hnot
        have hv := p6a_vertAt_some hostOf locIdx h0 i v hvi
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, hv.2⟩
  rw [hsum_vert h]
  refine Finset.sum_congr rfl fun v _ => hsum_vert h' _

private lemma p6a_seam_symm {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (e : p6a_SeamIdx adj) (h h' : Fin numHost)
    (he_eq : (e.1.1 = h ∧ e.1.2 = h') ∨ (e.1.1 = h' ∧ e.1.2 = h)) :
    (fun ab => seamOrderedW D numCols hD (col h) (col h') (p6a_vPres hostOf locIdx h)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ab) =
    (fun ab => seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1) ab) := by
  funext ab
  dsimp only [seamOrderedW]
  set p := (locPairEquiv D hD).symm ab
  rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have hcol_ne : (col e.1.1).1 ≠ (col e.1.2).1 :=
      Fin.val_ne_of_ne (hcol e.1.1 e.1.2
        (fun h0 => by have hlt0 := e.2.1; rw [h0] at hlt0; exact lt_irrefl _ hlt0) (Or.inl e.2.2))
    by_cases hlt : (col e.1.2).1 < (col e.1.1).1
    · have hgt : ¬ (col e.1.1).1 < (col e.1.2).1 := by omega
      rw [if_pos hlt, if_neg hgt]
      cases h1 : p6a_vertAt hostOf locIdx e.1.2 p.1 <;> cases h2 : p6a_vertAt hostOf locIdx e.1.1 p.2
      · simp [p6a_vPres, h1, h2]
      · have h2' := p6a_vertAt_some hostOf locIdx e.1.1 p.2 _ h2
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, h2'.1,
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2), Nat.zero_div]
      · have h1' := p6a_vertAt_some hostOf locIdx e.1.2 p.1 _ h1
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, h1'.1,
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.2 e.1.1 (Or.inr (hadj_symm _ _ ▸ e.2.2)), Nat.zero_div]
      · have h1' := p6a_vertAt_some hostOf locIdx e.1.2 p.1 _ h1
        have h2' := p6a_vertAt_some hostOf locIdx e.1.1 p.2 _ h2
        simp only [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, Option.isSome_some, ite_true,
          h1'.1, h2'.1, p6a_nbrOf_eq adj hadj_symm col hcol e.1.2 e.1.1 (Or.inr (hadj_symm _ _ ▸ e.2.2)),
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2), hbw_symm]
    · have hgt : (col e.1.1).1 < (col e.1.2).1 := by omega
      rw [if_neg hlt, if_pos hgt]
      cases h1 : p6a_vertAt hostOf locIdx e.1.2 p.2 <;> cases h2 : p6a_vertAt hostOf locIdx e.1.1 p.1
      · simp [p6a_vPres, h1, h2]
      · have h2' := p6a_vertAt_some hostOf locIdx e.1.1 p.1 _ h2
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, h2'.1,
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2), Nat.zero_div]
      · have h1' := p6a_vertAt_some hostOf locIdx e.1.2 p.2 _ h1
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, h1'.1,
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.2 e.1.1 (Or.inr (hadj_symm _ _ ▸ e.2.2)), Nat.zero_div]
      · have h1' := p6a_vertAt_some hostOf locIdx e.1.2 p.2 _ h1
        have h2' := p6a_vertAt_some hostOf locIdx e.1.1 p.1 _ h2
        simp only [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, h2, Option.isSome_some, ite_true,
          h1'.1, h2'.1, p6a_nbrOf_eq adj hadj_symm col hcol e.1.2 e.1.1 (Or.inr (hadj_symm _ _ ▸ e.2.2)),
          p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2), hbw_symm]

private lemma p6a_hq_agree {D g numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (hg : 1 ≤ g) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (h : Fin numHost) :
    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = true →
      part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
        (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨0, by omega⟩ =
        p6a_qV R adj col hostOf locIdx inBundleW v) ∧
    ((∀ v : Fin numVerts, hostOf v = h → isAnchor v = false) →
      part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
        (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨0, by omega⟩ = 0) ∧
    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = false →
      part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
        (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + (locIdx v).1, by omega⟩ =
        p6a_qV R adj col hostOf locIdx inBundleW v) ∧
    (∀ e : p6a_SeamIdx adj, ∀ r : Fin g,
      ((e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
       (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1))) →
      part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
        (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + 100 * D + r.1, by omega⟩ =
        p6a_qSeam R adj hostOf inBundleW e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv ha
    have hex : ∃ i : Fin (100 * D), p6a_vPres hostOf locIdx h i = true ∧ p6a_vAnc hostOf locIdx isAnchor h i = true :=
      ⟨locIdx v, by simp [p6a_vPres, p6a_vAnc, ← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v, ha]⟩
    dsimp only [part6a_locQ]; rw [dif_pos rfl, dif_pos hex]
    have hsp := Classical.choose_spec hex
    have hvi : p6a_vertAt hostOf locIdx h (Classical.choose hex) = some v := by
      cases hopt : p6a_vertAt hostOf locIdx h (Classical.choose hex) with
      | none =>
        exfalso; have hsp1 := hsp.1; dsimp only [p6a_vPres] at hsp1; rw [hopt] at hsp1; simp at hsp1
      | some w =>
        have hw := p6a_vertAt_some hostOf locIdx h _ w hopt
        have : w = v := (hanc_uniq v w ha (hv.trans hw.1.symm)).symm
        rw [this]
    simp only [p6a_Q_loc, hvi, p6a_qV]
  · intro hno
    have hnot : ¬ ∃ i : Fin (100 * D), p6a_vPres hostOf locIdx h i = true ∧ p6a_vAnc hostOf locIdx isAnchor h i = true := by
      rintro ⟨i, hp, ha⟩
      cases hopt : p6a_vertAt hostOf locIdx h i with
      | none => simp [p6a_vPres, hopt] at hp
      | some v =>
        have hv := p6a_vertAt_some hostOf locIdx h i v hopt
        simp [p6a_vAnc, hopt, hno v hv.1] at ha
    dsimp only [part6a_locQ]; rw [dif_pos rfl, dif_neg hnot]
  · intro v hv ha
    have hl := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
      (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.2.2 (locIdx v)
    rw [hl]
    have hvi : p6a_vertAt hostOf locIdx h (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
    simp only [p6a_vPres, p6a_vAnc, hvi, Option.isSome_some, ha, and_self, ite_true, p6a_Q_loc, p6a_qV]
  · intro e r hside
    rcases hside with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · have hl := (part6a_local_props D g numCols hD hg (col e.1.1) (p6a_nbrPres adj col e.1.1)
        (p6a_vPres hostOf locIdx e.1.1) (p6a_vAnc hostOf locIdx isAnchor e.1.1)
        (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)).2.2.2.2.1 r (col e.1.2) hr
      rw [hl, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
    · have hl := (part6a_local_props D g numCols hD hg (col e.1.2) (p6a_nbrPres adj col e.1.2)
        (p6a_vPres hostOf locIdx e.1.2) (p6a_vAnc hostOf locIdx isAnchor e.1.2)
        (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.2)).2.2.2.2.1 r (col e.1.1) hr
      rw [hl, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.2 e.1.1 (hadj_symm _ _ ▸ e.2.2),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hbw_symm]

private noncomputable def p6a_vRemEdge {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (v : Fin numVerts) (q : Fin (p6a_remV R adj col hostOf locIdx inBundleW v)) :
    p6a_RemIdx R inBundleW :=
  let fRem : Fin (numCols * (100 * D)) → ℕ := fun k =>
    let cj := (cjEquiv D numCols hD).symm k; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R
  let hRemSum : (∑ k, fRem k) = p6a_remV R adj col hostOf locIdx inBundleW v :=
    sum_cj_eq hD (fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j % R)
  let kj := (flatEquiv fRem).symm (Fin.cast hRemSum.symm q)
  let cj := (cjEquiv D numCols hD).symm kj.1
  have hpos : 0 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R :=
    Nat.pos_of_ne_zero fun h0 => by have hkj : kj.2.1 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R := kj.2.2; omega
  match h1 : p6a_nbrOf adj col (hostOf v) cj.1 with
  | none => (by dsimp only [p6a_bwLoc] at hpos; rw [h1] at hpos; simp [Nat.zero_mod] at hpos : False).elim
  | some h' =>
    match h2 : p6a_vertAt hostOf locIdx h' cj.2 with
    | none => (by dsimp only [p6a_bwLoc] at hpos; simp only [h1, h2] at hpos; simp [Nat.zero_mod] at hpos : False).elim
    | some u =>
      have hlt_bw : kj.2.1 < inBundleW v u % R := by
        let n := kj.2.1
        have hkj : n < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R := kj.2.2
        have hbw : p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 = inBundleW v u := by
          dsimp only [p6a_bwLoc]; simp only [h1, h2]
        rw [hbw] at hkj; exact hkj
      have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hlt_bw; simp [Nat.zero_mod] at hlt_bw
      if hvu : v.1 < u.1 then ⟨⟨(v, u), hvu⟩, ⟨kj.2.1, hlt_bw⟩⟩
      else ⟨⟨(u, v), by have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩,
        ⟨kj.2.1, hbw_symm v u ▸ hlt_bw⟩⟩

private noncomputable def p6a_cellTuple {D g numCols numHost numVerts : ℕ}
    (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (R : ℕ) (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (I_seam : ∀ e : p6a_SeamIdx adj, Fin R → StrictPart (hOfQ (p6a_qSeam R adj hostOf inBundleW e)))
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (p6a_qV R adj col hostOf locIdx inBundleW v)))
    (h : Fin numHost) (sp : Fin R) (s : Fin (1 + 100 * D + g)) :
    StrictPart (hOfQ (part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h)
      (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW h) s)) :=
  have hq_agree := p6a_hq_agree hD hg R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm h
  if hs0 : s.1 = 0 then
    if hanc : ∃ v : Fin numVerts, hostOf v = h ∧ isAnchor v = true then
      let v := Classical.choose hanc
      ⟨(I_vert v sp).1, by
        have hv := Classical.choose_spec hanc
        have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs', hq_agree.1 v hv.1 hv.2]; exact (I_vert v sp).2⟩
    else
      ⟨(encOfQ 0 Fin.elim0).1, by
        have hno : ∀ v, hostOf v = h → isAnchor v = false := fun v hv => by
          by_contra hne; exact hanc ⟨v, hv, Bool.eq_true_of_not_eq_false hne⟩
        have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs', hq_agree.2.1 hno]; exact (encOfQ 0 Fin.elim0).2⟩
  else if hs1 : s.1 < 1 + 100 * D then
    let i : Fin (100 * D) := ⟨s.1 - 1, by omega⟩
    match hvi : p6a_vertAt hostOf locIdx h i with
    | some v =>
      if ha : isAnchor v = false then
        ⟨(I_vert v sp).1, by
          have hv := p6a_vertAt_some hostOf locIdx h i v hvi
          have hval : (locIdx v).1 = i.1 := congrArg Fin.val hv.2
          have hi_val : i.1 = s.1 - 1 := rfl
          have hs' : s = ⟨1 + (locIdx v).1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hs', hq_agree.2.2.1 v hv.1 ha]; exact (I_vert v sp).2⟩
      else
        ⟨(encOfQ 0 Fin.elim0).1, by
          have hl := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
            (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
            (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.2.2 i
          have hs' : s = ⟨1 + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have ha' : p6a_vAnc hostOf locIdx isAnchor h i = true := by simp [p6a_vAnc, hvi, Bool.eq_true_of_not_eq_false ha]
          rw [hs', hl, if_neg (by simp [ha'])]; exact (encOfQ 0 Fin.elim0).2⟩
    | none =>
      ⟨(encOfQ 0 Fin.elim0).1, by
        have hl := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
          (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
          (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.2.2 i
        have hs' : s = ⟨1 + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hp' : p6a_vPres hostOf locIdx h i = false := by simp [p6a_vPres, hvi]
        rw [hs', hl, if_neg (by simp [hp'])]; exact (encOfQ 0 Fin.elim0).2⟩
  else
    let r : Fin g := ⟨s.1 - (1 + 100 * D), by omega⟩
    match hrc : part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r with
    | none =>
      ⟨(encOfQ 0 Fin.elim0).1, by
        have hl := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
          (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
          (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.1 r hrc
        have hs' : s = ⟨1 + 100 * D + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hs', hl]; exact (encOfQ 0 Fin.elim0).2⟩
    | some c' =>
      have hc' := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
        (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
        (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.1 r c' hrc
      match hnb : p6a_nbrOf adj col h c' with
      | none => (by simp [p6a_nbrPres, hnb] at hc' : False).elim
      | some h' =>
        have hh' := p6a_nbrOf_some adj col h c' h' hnb
        have hne_hh' : h ≠ h' := fun heq => hc'.1 (by rw [← hh'.2, heq])
        have hadj_hh' : adj h h' = true := by
          rcases hh'.1 with rfl | h1; exact (hne_hh' rfl).elim; exact h1
        if hlt : h.1 < h'.1 then
          let e : p6a_SeamIdx adj := ⟨(h, h'), hlt, hadj_hh'⟩
          ⟨(I_seam e sp).1, by
            have hs' : s = ⟨1 + 100 * D + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hq := hq_agree.2.2.2 e r (Or.inl ⟨rfl, by simpa [e, hh'.2] using hrc⟩)
            rw [hs', hq]; exact (I_seam e sp).2⟩
        else
          have hgt : h'.1 < h.1 := by have hne' : h.1 ≠ h'.1 := Fin.val_ne_of_ne hne_hh'; omega
          let e : p6a_SeamIdx adj := ⟨(h', h), hgt, hadj_symm h h' ▸ hadj_hh'⟩
          ⟨(I_seam e sp).1, by
            have hs' : s = ⟨1 + 100 * D + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hq := hq_agree.2.2.2 e r (Or.inr ⟨rfl, by simpa [e, hh'.2] using hrc⟩)
            rw [hs', hq]; exact (I_seam e sp).2⟩

private lemma p6a_hcell_agree {D g numCols numHost numVerts : ℕ}
    (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (R : ℕ) (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (I_seam : ∀ e : p6a_SeamIdx adj, Fin R → StrictPart (hOfQ (p6a_qSeam R adj hostOf inBundleW e)))
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (p6a_qV R adj col hostOf locIdx inBundleW v)))
    (h : Fin numHost) (sp : Fin R) :
    let ct := p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
      hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp
    (∀ v, hostOf v = h → isAnchor v = true → (ct ⟨0, by omega⟩).1 = (I_vert v sp).1) ∧
    ((∀ v, hostOf v = h → isAnchor v = false) → (ct ⟨0, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
    (∀ i : Fin (100 * D),
      (∀ v, hostOf v = h → locIdx v = i → isAnchor v = false → (ct ⟨1 + i.1, by omega⟩).1 = (I_vert v sp).1) ∧
      ((∀ v, hostOf v = h → locIdx v = i → isAnchor v = true) → (ct ⟨1 + i.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1)) ∧
    (∀ r : Fin g,
      (part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = none →
        (ct ⟨1 + 100 * D + r.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
      (∀ e : p6a_SeamIdx adj,
        ((e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
         (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1))) →
        (ct ⟨1 + 100 * D + r.1, by omega⟩).1 = (I_seam e sp).1)) := by
  intro ct
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv ha
    have hex : ∃ w, hostOf w = h ∧ isAnchor w = true := ⟨v, hv, ha⟩
    dsimp only [ct, p6a_cellTuple]; rw [dif_pos rfl, dif_pos hex]
    have hw := Classical.choose_spec hex
    have hch_v : Classical.choose hex = v := (hanc_uniq v _ ha (hv.trans hw.1.symm)).symm
    change (I_vert (Classical.choose hex) sp).1 = (I_vert v sp).1
    rw [hch_v]
  · intro hno
    have hnot : ¬ ∃ w, hostOf w = h ∧ isAnchor w = true := by
      rintro ⟨w, hw, ha⟩; rw [hno w hw] at ha; cases ha
    dsimp only [ct, p6a_cellTuple]; rw [dif_pos rfl, dif_neg hnot]
  · intro i
    refine ⟨fun v hv hl ha => ?_, fun hall => ?_⟩
    · dsimp only [ct, p6a_cellTuple]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hi' : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
      have hvi : p6a_vertAt hostOf locIdx h ⟨1 + i.1 - 1, by omega⟩ = some v := by
        rw [hi', ← hv, ← hl, p6a_vertAt_eq hostOf locIdx hloc_inj v]
      split
      · rename_i v' hv'; rw [hvi] at hv'; cases hv'; simp only [dif_pos ha]
      · rename_i hnone; rw [hvi] at hnone; cases hnone
    · dsimp only [ct, p6a_cellTuple]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hi' : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
      split
      · rename_i v hvi
        have hv := p6a_vertAt_some hostOf locIdx h _ v hvi
        have ha : isAnchor v = true := hall v hv.1 (by rw [← hi']; exact hv.2)
        rw [dif_neg (by rw [ha]; decide)]
      · rfl
  · intro r
    refine ⟨fun hnone => ?_, fun e hside => ?_⟩
    · dsimp only [ct, p6a_cellTuple]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hr' : (⟨1 + 100 * D + r.1 - (1 + 100 * D), by omega⟩ : Fin g) = r := Fin.ext (by dsimp; omega)
      split
      · rfl
      · rename_i c' hrc; rw [hr', hnone] at hrc; cases hrc
    · dsimp only [ct, p6a_cellTuple]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hr' : (⟨1 + 100 * D + r.1 - (1 + 100 * D), by omega⟩ : Fin g) = r := Fin.ext (by dsimp; omega)
      split
      · rename_i hrc
        rcases hside with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> (rw [hr', hr] at hrc; cases hrc)
      · rename_i c' hrc
        rcases hside with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
        · rw [hr', hr] at hrc; cases hrc
          have hnb := p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2)
          split
          · rename_i hn; rw [hnb] at hn; cases hn
          · rename_i h' hh'; rw [hnb] at hh'; cases hh'; rw [dif_pos e.2.1]
        · rw [hr', hr] at hrc; cases hrc
          have hnb := p6a_nbrOf_eq adj hadj_symm col hcol e.1.2 e.1.1 (Or.inr (hadj_symm _ _ ▸ e.2.2))
          have hnot : ¬ e.1.2.1 < e.1.1.1 := by have := e.2.1; omega
          split
          · rename_i hn; rw [hnb] at hn; cases hn
          · rename_i h' hh'; rw [hnb] at hh'; cases hh'; rw [dif_neg hnot]

private noncomputable def p6a_bitsOfBulkV {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool) (v : Fin numVerts) (sp : Fin R) :
    Fin (p6a_qV R adj col hostOf locIdx inBundleW v) → Bool := fun pos =>
  let fBulkV : Fin (numCols * (100 * D)) → ℕ := fun k =>
    let cj := (cjEquiv D numCols hD).symm k; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R
  let hSum : (∑ k, fBulkV k) = p6a_qV R adj col hostOf locIdx inBundleW v :=
    sum_cj_eq hD (fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R)
  let kj := (flatEquiv fBulkV).symm (Fin.cast hSum.symm pos)
  let cj := (cjEquiv D numCols hD).symm kj.1
  have hpos : 0 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R :=
    Nat.pos_of_ne_zero fun h0 => by
      have hkj : kj.2.1 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R := kj.2.2; omega
  match h1 : p6a_nbrOf adj col (hostOf v) cj.1 with
  | none => (by dsimp only [p6a_bwLoc] at hpos; rw [h1] at hpos; simp [Nat.zero_div] at hpos : False).elim
  | some h' =>
    match h2 : p6a_vertAt hostOf locIdx h' cj.2 with
    | none => (by dsimp only [p6a_bwLoc] at hpos; simp only [h1, h2] at hpos; simp [Nat.zero_div] at hpos : False).elim
    | some u =>
      have hlt : kj.2.1 < inBundleW v u / R := by
        let n := kj.2.1
        have hkj : n < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R := kj.2.2
        have hbw : p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 = inBundleW v u := by
          dsimp only [p6a_bwLoc]; simp only [h1, h2]
        rw [hbw] at hkj; exact hkj
      have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hlt; simp [Nat.zero_div] at hlt
      if hvu : v.1 < u.1 then assignBulk sp ⟨⟨(v, u), hvu⟩, ⟨kj.2.1, hlt⟩⟩
      else assignBulk sp ⟨⟨(u, v), by have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩,
        ⟨kj.2.1, hbw_symm v u ▸ hlt⟩⟩

private noncomputable def p6a_bitsOfBulkSeam {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool) (e : p6a_SeamIdx adj) (sp : Fin R) :
    Fin (p6a_qSeam R adj hostOf inBundleW e) → Bool := fun pos =>
  let fS := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
    (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
  have hS_sum : (∑ x, fS x) = p6a_qSeam R adj hostOf inBundleW e := by
    rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
  let abk := (flatEquiv fS).symm (Fin.cast hS_sum.symm pos)
  let p := (locPairEquiv D hD).symm abk.1
  let i1 := if (col e.1.1).1 < (col e.1.2).1 then p.1 else p.2
  let i2 := if (col e.1.1).1 < (col e.1.2).1 then p.2 else p.1
  have hpos : 0 < fS abk.1 := Nat.pos_of_ne_zero fun h0 => by have hlt0 := abk.2.2; omega
  have hnb := p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2)
  match h1 : p6a_vertAt hostOf locIdx e.1.1 i1 with
  | none =>
    (by
      dsimp only [fS, seamOrderedW, i1, p] at hpos h1
      by_cases hlt : (col e.1.1).1 < (col e.1.2).1
      · simp only [if_pos hlt] at hpos h1; simp [p6a_vPres, h1] at hpos
      · simp only [if_neg hlt] at hpos h1; simp [p6a_vPres, h1] at hpos : False).elim
  | some v =>
    match h2 : p6a_vertAt hostOf locIdx e.1.2 i2 with
    | none =>
      (by
        have hv := p6a_vertAt_some hostOf locIdx e.1.1 i1 v h1
        dsimp only [fS, seamOrderedW, i1, i2, p] at hpos h1 h2
        by_cases hlt : (col e.1.1).1 < (col e.1.2).1
        · simp only [if_pos hlt] at hpos h1 h2
          simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2, Nat.zero_div] at hpos
        · simp only [if_neg hlt] at hpos h1 h2
          simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2, Nat.zero_div] at hpos : False).elim
    | some u =>
      have hlt_q : abk.2.1 < inBundleW v u / R := by
        let n := abk.2.1
        have h1' : n < fS abk.1 := abk.2.2
        have hv := p6a_vertAt_some hostOf locIdx e.1.1 i1 v h1
        have hfS_eq : fS abk.1 = inBundleW v u / R := by
          dsimp only [fS, seamOrderedW]
          by_cases hlt : (col e.1.1).1 < (col e.1.2).1
          · simp only [if_pos hlt] at h1 h2 ⊢; simp only [i1, i2, p, if_pos hlt] at h1 h2
            simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2]
          · simp only [if_neg hlt] at h1 h2 ⊢; simp only [i1, i2, p, if_neg hlt] at h1 h2
            simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2]
        rw [hfS_eq] at h1'; exact h1'
      have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hlt_q; simp [Nat.zero_div] at hlt_q
      if hvu : v.1 < u.1 then assignBulk sp ⟨⟨(v, u), hvu⟩, ⟨abk.2.1, hlt_q⟩⟩
      else assignBulk sp ⟨⟨(u, v), by have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩,
        ⟨abk.2.1, hbw_symm v u ▸ hlt_q⟩⟩

private lemma p6a_bitsV_at {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool)
    (v u : Fin numVerts) (sp : Fin R) (k : ℕ) (hk : k < inBundleW v u / R) :
    let fBulkV : Fin (numCols * (100 * D)) → ℕ := fun x =>
      let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R
    let hSum : (∑ x, fBulkV x) = p6a_qV R adj col hostOf locIdx inBundleW v :=
      sum_cj_eq hD (fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R)
    let idx := cjEquiv D numCols hD (col (hostOf u), locIdx u)
    have hfk : fBulkV idx = inBundleW v u / R := by
      have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
        have hpos : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at hk; omega
        rcases hbw_adj v u hpos with h | h; exact Or.inl h.symm; exact Or.inr h
      dsimp only [fBulkV, idx, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
      simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
    p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp
      (Fin.cast hSum (flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)) =
    if hvu : v.1 < u.1 then assignBulk sp ⟨⟨(v, u), hvu⟩, ⟨k, hk⟩⟩
    else assignBulk sp ⟨⟨(u, v), by
      have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl, Nat.zero_div] at hk; omega
      have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩, ⟨k, hbw_symm v u ▸ hk⟩⟩ := by
  intro fBulkV hSum idx hfk
  have hpos_bw : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at hk; omega
  have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
    rcases hbw_adj v u hpos_bw with h | h; exact Or.inl h.symm; exact Or.inr h
  dsimp only [p6a_bitsOfBulkV]
  have hcast : Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R).symm
      (Fin.cast hSum (flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)) =
      flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩ := Fin.ext (by simp)
  have hval : (flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R)).symm
      (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R).symm
        (Fin.cast hSum (flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩))) =
      ⟨idx, ⟨k, by change k < fBulkV idx; rw [hfk]; exact hk⟩⟩ := by
    change (flatEquiv fBulkV).symm _ = _; rw [hcast, Equiv.symm_apply_apply]
  have hval1 : ((flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R)).symm
      (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R).symm
        (Fin.cast hSum (flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)))).1 = idx := congrArg Sigma.fst hval
  have hval2 : ((flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R)).symm
      (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R).symm
        (Fin.cast hSum (flatEquiv fBulkV ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)))).2.1 = k := by
    have := congrArg (fun p : Σ x : Fin (numCols * (100 * D)), Fin (fBulkV x) => p.2.1) hval; exact this
  have hnb : p6a_nbrOf adj col (hostOf v) ((cjEquiv D numCols hD).symm idx).1 = some (hostOf u) := by
    dsimp only [idx]; rw [Equiv.symm_apply_apply]; exact p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u
  have hvt : p6a_vertAt hostOf locIdx (hostOf u) ((cjEquiv D numCols hD).symm idx).2 = some u := by
    dsimp only [idx]; rw [Equiv.symm_apply_apply]; exact p6a_vertAt_eq hostOf locIdx hloc_inj u
  split
  · rename_i h1; exfalso; rw [hval1, hnb] at h1; cases h1
  · rename_i h' h1
    have hh' : h' = hostOf u := by rw [hval1, hnb] at h1; exact Option.some.inj h1.symm
    split
    · rename_i h2; exfalso; rw [hval1, hh', hvt] at h2; cases h2
    · rename_i u' h2
      have hu' : u' = u := by rw [hval1, hh', hvt] at h2; exact Option.some.inj h2.symm
      subst u'
      by_cases hvu : v.1 < u.1
      · rw [dif_pos hvu, dif_pos hvu]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval2))
      · rw [dif_neg hvu, dif_neg hvu]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval2))

private lemma p6a_bitsSeam_at {D numCols numHost numVerts : ℕ} (hD : 1 ≤ D) (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool)
    (e : p6a_SeamIdx adj) (v u : Fin numVerts) (sp : Fin R) (k : ℕ)
    (hv : hostOf v = e.1.1) (hu : hostOf u = e.1.2) (hk : k < inBundleW v u / R) :
    let fS := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
    have hS : (∑ x, fS x) = p6a_qSeam R adj hostOf inBundleW e := by
      rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
    let ab := if (col e.1.1).1 < (col e.1.2).1 then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v)
    have hfab : fS ab = inBundleW v u / R := by
      dsimp only [fS, seamOrderedW, ab]
      have hnb := p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2)
      have hv1 : p6a_vertAt hostOf locIdx e.1.1 (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
      have hu1 : p6a_vertAt hostOf locIdx e.1.2 (locIdx u) = some u := by rw [← hu, p6a_vertAt_eq hostOf locIdx hloc_inj u]
      by_cases hlt : (col e.1.1).1 < (col e.1.2).1
      · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply]
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, hv1, hv, hnb, hu1]
      · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply]
        simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, hv1, hv, hnb, hu1]
    p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp
      (Fin.cast hS (flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩)) =
    if hvu : v.1 < u.1 then assignBulk sp ⟨⟨(v, u), hvu⟩, ⟨k, hk⟩⟩
    else assignBulk sp ⟨⟨(u, v), by
      have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl, Nat.zero_div] at hk; omega
      have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩, ⟨k, hbw_symm v u ▸ hk⟩⟩ := by
  intro fS hS ab hfab
  dsimp only [p6a_bitsOfBulkSeam]
  have hcast : Fin.cast hS.symm (Fin.cast hS (flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩)) =
      flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩ := Fin.ext (by simp)
  have hval : (flatEquiv fS).symm (Fin.cast hS.symm (Fin.cast hS (flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩))) =
      ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩ := by rw [hcast, Equiv.symm_apply_apply]
  have hval1 : ((flatEquiv fS).symm (Fin.cast hS.symm (Fin.cast hS (flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩)))).1 = ab :=
    congrArg Sigma.fst hval
  have hval2 : ((flatEquiv fS).symm (Fin.cast hS.symm (Fin.cast hS (flatEquiv fS ⟨ab, ⟨k, by rw [hfab]; exact hk⟩⟩)))).2.1 = k :=
    congrArg (fun p : Σ x, Fin (fS x) => p.2.1) hval
  have hi1 : (if (col e.1.1).1 < (col e.1.2).1 then ((locPairEquiv D hD).symm ab).1 else ((locPairEquiv D hD).symm ab).2) = locIdx v := by
    dsimp only [ab]; by_cases hlt : (col e.1.1).1 < (col e.1.2).1
    · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply]
    · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply]
  have hi2 : (if (col e.1.1).1 < (col e.1.2).1 then ((locPairEquiv D hD).symm ab).2 else ((locPairEquiv D hD).symm ab).1) = locIdx u := by
    dsimp only [ab]; by_cases hlt : (col e.1.1).1 < (col e.1.2).1
    · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply]
    · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply]
  have hv1 : p6a_vertAt hostOf locIdx e.1.1 (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
  have hu1 : p6a_vertAt hostOf locIdx e.1.2 (locIdx u) = some u := by rw [← hu, p6a_vertAt_eq hostOf locIdx hloc_inj u]
  split
  · rename_i h1; exfalso; rw [hval1, hi1, hv1] at h1; cases h1
  · rename_i v' h1
    have hv' : v' = v := by rw [hval1, hi1, hv1] at h1; exact Option.some.inj h1.symm
    subst v'
    split
    · rename_i h2; exfalso; rw [hval1, hi2, hu1] at h2; cases h2
    · rename_i u' h2
      have hu' : u' = u := by rw [hval1, hi2, hu1] at h2; exact Option.some.inj h2.symm
      subst u'
      by_cases hvu : v.1 < u.1
      · rw [dif_pos hvu, dif_pos hvu]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval2))
      · rw [dif_neg hvu, dif_neg hvu]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval2))

private lemma p6a_on_image_locForm {D g numCols numHost numVerts : ℕ}
    (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool) (h : Fin numHost) (sp : Fin R) :
    part6a_locForm D g numCols hD hOfQ encOfQ K (col h) (p6a_nbrPres adj col h)
      (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW h)
      (p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
        hloc_inj hanc_uniq hbw_symm
        (fun e sp' => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp'))
        (fun v sp' => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp'))
        h sp) = 1 := by
  have hq_agree := p6a_hq_agree hD hg R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm h
  have hcell_agree := p6a_hcell_agree hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
    hloc_inj hanc_uniq hbw_symm
    (fun e sp' => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp'))
    (fun v sp' => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp')) h sp
  dsimp only [part6a_locForm]
  have hmem_enc : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (f : Fin q₂ → Bool) (x : StrictPart (hOfQ q₁)),
      x.1 = (encOfQ q₂ f).1 → ∃ bits : Fin q₁ → Bool, encOfQ q₁ bits = x := by
    rintro q₁ _ rfl f x hx; exact ⟨f, Subtype.ext hx.symm⟩
  have hdec : ∀ s : Fin (1 + 100 * D + g), ∃ bits, encOfQ _ bits =
      p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
        hloc_inj hanc_uniq hbw_symm
        (fun e sp' => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp'))
        (fun v sp' => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp'))
        h sp s := by
    intro s
    by_cases hs0 : s.1 = 0
    · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
      rw [hs_eq]
      by_cases hanc : ∃ v : Fin numVerts, hostOf v = h ∧ isAnchor v = true
      · obtain ⟨v, hv, ha⟩ := hanc
        exact hmem_enc _ _ (hq_agree.1 v hv ha) _ _ (hcell_agree.1 v hv ha)
      · have hno : ∀ v, hostOf v = h → isAnchor v = false := fun v hv => by
          by_contra hne; exact hanc ⟨v, hv, Bool.eq_true_of_not_eq_false hne⟩
        exact hmem_enc _ 0 (hq_agree.2.1 hno) Fin.elim0 _ (hcell_agree.2.1 hno)
    · by_cases hs1 : s.1 < 1 + 100 * D
      · let i : Fin (100 * D) := ⟨s.1 - 1, by omega⟩
        have hs_eq : s = ⟨1 + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hs_eq]
        cases hvi : p6a_vertAt hostOf locIdx h i with
        | none =>
          have hall : ∀ v, hostOf v = h → locIdx v = i → isAnchor v = true := fun v hv hl => by
            rw [← hv, ← hl, p6a_vertAt_eq hostOf locIdx hloc_inj v] at hvi; cases hvi
          have hq0 : part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
              (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + i.1, by omega⟩ = 0 := by
            rw [(part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
              (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.2.2 i]
            simp [p6a_vPres, hvi]
          exact hmem_enc _ 0 hq0 Fin.elim0 _ ((hcell_agree.2.2.1 i).2 hall)
        | some v =>
          have hv := p6a_vertAt_some hostOf locIdx h i v hvi
          by_cases ha : isAnchor v = false
          · have hq_i : part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
                (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + i.1, by omega⟩ =
                p6a_qV R adj col hostOf locIdx inBundleW v := by
              have hs_i : (⟨1 + i.1, by omega⟩ : Fin (1 + 100 * D + g)) = ⟨1 + (locIdx v).1, by omega⟩ :=
                Fin.ext (by dsimp only; exact congrArg (1 + ·) (congrArg Fin.val hv.2.symm))
              rw [hs_i]; exact hq_agree.2.2.1 v hv.1 ha
            exact hmem_enc _ _ hq_i _ _ ((hcell_agree.2.2.1 i).1 v hv.1 hv.2 ha)
          · have ha' : isAnchor v = true := Bool.eq_true_of_not_eq_false ha
            have hall : ∀ w, hostOf w = h → locIdx w = i → isAnchor w = true := fun w hw hl => by
              have : w = v := hloc_inj w v (hw.trans hv.1.symm) (hl.trans hv.2.symm)
              rw [this, ha']
            have hq0 : part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
                (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + i.1, by omega⟩ = 0 := by
              rw [(part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
                (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.2.2 i]
              simp [p6a_vAnc, hvi, ha']
            exact hmem_enc _ 0 hq0 Fin.elim0 _ ((hcell_agree.2.2.1 i).2 hall)
      · let r : Fin g := ⟨s.1 - (1 + 100 * D), by omega⟩
        have hs_eq : s = ⟨1 + 100 * D + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hs_eq]
        cases hrc : part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r with
        | none =>
          have hq0 := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
            (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.2.1 r hrc
          exact hmem_enc _ 0 hq0 Fin.elim0 _ ((hcell_agree.2.2.2 r).1 hrc)
        | some c' =>
          have hc' := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
            (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.1 r c' hrc
          cases hnb : p6a_nbrOf adj col h c' with
          | none => exfalso; simp [p6a_nbrPres, hnb] at hc'
          | some h' =>
            have hh' := p6a_nbrOf_some adj col h c' h' hnb
            have hne_hh' : h ≠ h' := fun heq => hc'.1 (by rw [← hh'.2, heq])
            have hadj_hh' : adj h h' = true := by rcases hh'.1 with rfl | h1; exact (hne_hh' rfl).elim; exact h1
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_hh') with hlt | hgt
            · let e : p6a_SeamIdx adj := ⟨(h, h'), hlt, hadj_hh'⟩
              have hside : (e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
                  (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1)) :=
                Or.inl ⟨rfl, by simpa [e, hh'.2] using hrc⟩
              exact hmem_enc _ _ (hq_agree.2.2.2 e r hside) _ _ ((hcell_agree.2.2.2 r).2 e hside)
            · let e : p6a_SeamIdx adj := ⟨(h', h), hgt, hadj_symm _ _ ▸ hadj_hh'⟩
              have hside : (e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
                  (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1)) :=
                Or.inr ⟨rfl, by simpa [e, hh'.2] using hrc⟩
              exact hmem_enc _ _ (hq_agree.2.2.2 e r hside) _ _ ((hcell_agree.2.2.2 r).2 e hside)
  rw [dif_pos hdec]
  have hbitsAt_enc : ∀ (s : Fin (1 + 100 * D + g)) (q : ℕ)
      (hq : part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
        (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) s = q)
      (f : Fin q → Bool),
      (p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
        hloc_inj hanc_uniq hbw_symm
        (fun e sp' => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp'))
        (fun v sp' => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp'))
        h sp s).1 = (encOfQ q f).1 →
      ∀ pos : Fin q, Classical.choose (hdec s) (Fin.cast hq.symm pos) = f pos := by
    intro s q hq f heq pos
    have hch := Classical.choose_spec (hdec s)
    have hgen : ∀ (q₁ q₂ : ℕ) (he : q₁ = q₂) (g₁ : Fin q₁ → Bool) (g₂ : Fin q₂ → Bool),
        (encOfQ q₁ g₁).1 = (encOfQ q₂ g₂).1 → ∀ p : Fin q₂, g₁ (Fin.cast he.symm p) = g₂ p := by
      rintro q₁ _ rfl g₁ g₂ hg p; exact congrFun ((encOfQ q₁).injective (Subtype.ext hg)) p
    exact hgen _ _ hq _ _ (by rw [hch, heq]) pos
  have hvBit_val : ∀ (i : Fin (100 * D)) (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D))
      (k : ℕ) (hk : k < p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j)
      (hvi : p6a_vertAt hostOf locIdx h i = some v)
      (u : Fin numVerts) (hnb : p6a_nbrOf adj col h c' = some (hostOf u))
      (hvj : p6a_vertAt hostOf locIdx (hostOf u) j = some u) (hku : k < inBundleW v u / R),
      (let fV (i : Fin (100 * D)) : Fin (numCols * (100 * D)) → ℕ := fun x =>
         let p := (cjEquiv D numCols hD).symm x; p6a_Q_loc R adj col hostOf locIdx inBundleW h i p.1 p.2
       let hV_sum (i : Fin (100 * D)) : (∑ x, fV i x) = ∑ c', ∑ j, p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j :=
         sum_cj_eq hD (fun c' j => p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j)
       let idx := cjEquiv D numCols hD (c', j)
       have hfk : fV i idx = p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j := by
         dsimp only [fV]; rw [Equiv.symm_apply_apply]
       let flatPos : Fin (∑ c', ∑ j, p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j) :=
         Fin.cast (hV_sum i) (flatEquiv (fV i) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)
       if hi : p6a_vPres hostOf locIdx h i = true ∧ p6a_vAnc hostOf locIdx isAnchor h i = false then
         Classical.choose (hdec ⟨1 + i.1, by omega⟩) (Fin.cast (by
           unfold part6a_locQ; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
           have hsub : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
           rw [hsub, if_pos hi]) flatPos)
       else if hanc : ∃ i0 : Fin (100 * D), p6a_vPres hostOf locIdx h i0 = true ∧ p6a_vAnc hostOf locIdx isAnchor h i0 = true then
         if heq : i = Classical.choose hanc then
           Classical.choose (hdec ⟨0, by omega⟩) (Fin.cast (by
             unfold part6a_locQ; dsimp only; rw [dif_pos rfl, dif_pos hanc, heq]) flatPos)
         else false
       else false) =
      if hvu : v.1 < u.1 then assignBulk sp ⟨⟨(v, u), hvu⟩, ⟨k, hku⟩⟩
      else assignBulk sp ⟨⟨(u, v), by
        have hne : v ≠ u := fun h => by subst h; rw [hbw_irrefl, Nat.zero_div] at hku; omega
        have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne; dsimp only; omega⟩, ⟨k, hbw_symm v u ▸ hku⟩⟩ := by
    intro i v c' j k hk hvi u hnb hvj hku
    have hv := p6a_vertAt_some hostOf locIdx h i v hvi
    have hu := p6a_vertAt_some hostOf locIdx (hostOf u) j u hvj
    have hc'_eq : col (hostOf u) = c' := (p6a_nbrOf_some adj col h c' (hostOf u) hnb).2
    have hQ_eq : p6a_Q_loc R adj col hostOf locIdx inBundleW h i =
        fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R := by funext c' j'; simp [p6a_Q_loc, hvi]
    let fBulkV : Fin (numCols * (100 * D)) → ℕ := fun x =>
      let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R
    let hBulkSum : (∑ x, fBulkV x) = p6a_qV R adj col hostOf locIdx inBundleW v :=
      sum_cj_eq hD (fun c' j' => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j' / R)
    let posV : Fin (p6a_qV R adj col hostOf locIdx inBundleW v) :=
      Fin.cast hBulkSum (flatEquiv fBulkV ⟨cjEquiv D numCols hD (col (hostOf u), locIdx u), ⟨k, by
        dsimp only [fBulkV]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hc'_eq, hu.2]
        dsimp only [p6a_bwLoc]; simp only [hv.1, hnb, hvj]; exact hku⟩⟩)
    have hflat_val : (Fin.cast (sum_cj_eq hD (fun c' j => p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j))
        (flatEquiv (fun x => let p := (cjEquiv D numCols hD).symm x; p6a_Q_loc R adj col hostOf locIdx inBundleW h i p.1 p.2)
          ⟨cjEquiv D numCols hD (c', j), ⟨k, by dsimp; rw [Equiv.symm_apply_apply]; exact hk⟩⟩)).1 = posV.1 := by
      simp only [posV, Fin.val_cast]
      change prefSum (fun x => let p := (cjEquiv D numCols hD).symm x; p6a_Q_loc R adj col hostOf locIdx inBundleW h i p.1 p.2) (cjEquiv D numCols hD (c', j)) + k =
        prefSum fBulkV (cjEquiv D numCols hD (col (hostOf u), locIdx u)) + k
      unfold prefSum; congr 1; refine Finset.sum_congr ?_ fun x _ => congrFun (congrFun hQ_eq ((cjEquiv D numCols hD).symm x).1) ((cjEquiv D numCols hD).symm x).2
      exact congrArg (fun k : Fin (numCols * (100 * D)) => Finset.univ.filter fun k' : Fin (numCols * (100 * D)) => k'.1 < k.1)
        (congrArg (cjEquiv D numCols hD) (Prod.ext hc'_eq.symm hu.2.symm))
    rw [← p6a_bitsV_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl hbw_adj assignBulk v u sp k hku]
    by_cases ha : isAnchor v = false
    · have hi : p6a_vPres hostOf locIdx h i = true ∧ p6a_vAnc hostOf locIdx isAnchor h i = false := by simp [p6a_vPres, p6a_vAnc, hvi, ha]
      rw [dif_pos hi]
      have hq : part6a_locQ D g numCols (col h) (p6a_nbrPres adj col h) (p6a_vPres hostOf locIdx h)
          (p6a_vAnc hostOf locIdx isAnchor h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h) ⟨1 + i.1, by omega⟩ =
          p6a_qV R adj col hostOf locIdx inBundleW v := by
        have hs_i : (⟨1 + i.1, by omega⟩ : Fin (1 + 100 * D + g)) = ⟨1 + (locIdx v).1, by omega⟩ :=
          Fin.ext (by dsimp only; exact congrArg (1 + ·) (congrArg Fin.val hv.2.symm))
        rw [hs_i]; exact hq_agree.2.2.1 v hv.1 ha
      have hdec_v := hbitsAt_enc ⟨1 + i.1, by omega⟩ _ hq _ ((hcell_agree.2.2.1 i).1 v hv.1 hv.2 ha) posV
      rw [← hdec_v]; exact congrArg (Classical.choose (hdec ⟨1 + i.1, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hflat_val))
    · have ha' : isAnchor v = true := Bool.eq_true_of_not_eq_false ha
      have hnot_hi : ¬ (p6a_vPres hostOf locIdx h i = true ∧ p6a_vAnc hostOf locIdx isAnchor h i = false) := by simp [p6a_vAnc, hvi, ha']
      have hanc : ∃ i0 : Fin (100 * D), p6a_vPres hostOf locIdx h i0 = true ∧ p6a_vAnc hostOf locIdx isAnchor h i0 = true :=
        ⟨i, by simp [p6a_vPres, p6a_vAnc, hvi, ha']⟩
      have heq_i : i = Classical.choose hanc := by
        have hsp := Classical.choose_spec hanc
        cases hopt : p6a_vertAt hostOf locIdx h (Classical.choose hanc) with
        | none => exfalso; have hsp1 := hsp.1; dsimp only [p6a_vPres] at hsp1; rw [hopt] at hsp1; simp at hsp1
        | some w =>
          have hw := p6a_vertAt_some hostOf locIdx h _ w hopt
          have hwv : w = v := (hanc_uniq v w ha' (hv.1.trans hw.1.symm)).symm
          rw [← hv.2, ← hwv, hw.2]
      rw [dif_neg hnot_hi, dif_pos hanc, dif_pos heq_i]
      have hq := hq_agree.1 v hv.1 ha'
      have hdec_v := hbitsAt_enc ⟨0, by omega⟩ _ hq _ (hcell_agree.1 v hv.1 ha') posV
      rw [← hdec_v]; exact congrArg (Classical.choose (hdec ⟨0, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hflat_val))
  rw [if_pos]; refine ⟨?_, ?_⟩
  · -- `okIntra`
    intro i₁ i₂ k h1 h2 hp1 hp2
    cases hv1 : p6a_vertAt hostOf locIdx h i₁ with
    | none => simp [p6a_vPres, hv1] at hp1
    | some v₁ =>
      cases hv2 : p6a_vertAt hostOf locIdx h i₂ with
      | none => simp [p6a_vPres, hv2] at hp2
      | some v₂ =>
        have hsp1 := p6a_vertAt_some hostOf locIdx h i₁ v₁ hv1
        have hsp2 := p6a_vertAt_some hostOf locIdx h i₂ v₂ hv2
        have hnb := p6a_nbrOf_eq adj hadj_symm col hcol h h (Or.inl rfl)
        have hk1 : k < inBundleW v₁ v₂ / R := by
          dsimp only [p6a_Q_loc, p6a_bwLoc] at h1; simp only [hv1, hsp1.1, hnb, hv2] at h1; exact h1
        have hk2 : k < inBundleW v₂ v₁ / R := hbw_symm v₁ v₂ ▸ hk1
        rw [hvBit_val i₁ v₁ (col h) i₂ k h1 hv1 v₂ (by rw [hsp2.1]; exact hnb) (by rw [hsp2.1]; exact hv2) hk1,
            hvBit_val i₂ v₂ (col h) i₁ k h2 hv2 v₁ (by rw [hsp1.1]; exact hnb) (by rw [hsp1.1]; exact hv1) hk2]
        have hne : v₁ ≠ v₂ := fun heq => by subst heq; rw [hbw_irrefl, Nat.zero_div] at hk1; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [dif_pos hlt, dif_neg (by omega)]
        · rw [dif_neg (by omega), dif_pos hgt]
  · -- `okSeam`
    intro r c' hr i j hi k hk
    cases hvi : p6a_vertAt hostOf locIdx h i with
    | none => simp [p6a_vPres, hvi] at hi
    | some v =>
      have hv := p6a_vertAt_some hostOf locIdx h i v hvi
      have hku_ex : ∃ u : Fin numVerts, p6a_nbrOf adj col h c' = some (hostOf u) ∧
          p6a_vertAt hostOf locIdx (hostOf u) j = some u ∧ k < inBundleW v u / R := by
        dsimp only [p6a_Q_loc, p6a_bwLoc] at hk; simp only [hvi, hv.1] at hk
        cases hnb : p6a_nbrOf adj col h c' with
        | none => simp only [hnb] at hk; simp [Nat.zero_div] at hk
        | some h' =>
          simp only [hnb] at hk
          cases hvj : p6a_vertAt hostOf locIdx h' j with
          | none => simp only [hvj] at hk; simp [Nat.zero_div] at hk
          | some u =>
            simp only [hvj] at hk; have hu := p6a_vertAt_some hostOf locIdx h' j u hvj
            exact ⟨u, by rw [hu.1], by rw [hu.1]; exact hvj, hk⟩
      obtain ⟨u, hnb, hvj, hku⟩ := hku_ex
      have hu := p6a_vertAt_some hostOf locIdx (hostOf u) j u hvj
      have hh' := p6a_nbrOf_some adj col h c' (hostOf u) hnb
      have hc'_ne := (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
        (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
        (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.1 r c' hr
      have hne_hh' : h ≠ hostOf u := fun heq => hc'_ne.1 (by rw [← hh'.2, heq])
      have hadj_hh' : adj h (hostOf u) = true := by rcases hh'.1 with h0 | h0; exact (hne_hh' h0.symm).elim; exact h0
      rw [hvBit_val i v c' j k hk hvi u hnb hvj hku]
      have hcol_ne : (col (hostOf u)).1 ≠ (col h).1 := Fin.val_ne_of_ne (by rw [hh'.2]; exact hc'_ne.1)
      have hne_vu : v ≠ u := fun h0 => by subst h0; rw [hbw_irrefl, Nat.zero_div] at hku; omega
      let ab_e : Fin ((100 * D) * (100 * D)) :=
        if (col h).1 < c'.1 then locPairEquiv D hD (i, j) else locPairEquiv D hD (j, i)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_hh') with hlt_h | hgt_h
      · let e : p6a_SeamIdx adj := ⟨(h, hostOf u), hlt_h, hadj_hh'⟩
        have hside : (e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
            (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1)) :=
          Or.inl ⟨rfl, by simpa [e, hh'.2] using hr⟩
        have hq := hq_agree.2.2.2 e r hside
        let fS_e := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
          (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
        have hS_e : (∑ x, fS_e x) = p6a_qSeam R adj hostOf inBundleW e := by
          rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
        have hfab_e : fS_e ab_e = inBundleW v u / R := by
          dsimp only [fS_e, seamOrderedW, ab_e, e]
          by_cases hlt : (col h).1 < c'.1
          · rw [if_pos hlt, hh'.2, if_pos hlt, Equiv.symm_apply_apply, if_pos hi]; simp [p6a_Q_loc, p6a_bwLoc, hvi, hv.1, hnb, hvj]
          · rw [if_neg hlt, hh'.2, if_neg hlt, Equiv.symm_apply_apply, if_pos hi]; simp [p6a_Q_loc, p6a_bwLoc, hvi, hv.1, hnb, hvj]
        let pos_e : Fin (p6a_qSeam R adj hostOf inBundleW e) := Fin.cast hS_e (flatEquiv fS_e ⟨ab_e, ⟨k, by rw [hfab_e]; exact hku⟩⟩)
        have hdec_e := hbitsAt_enc ⟨1 + 100 * D + r.1, by omega⟩ _ hq _ ((hcell_agree.2.2.2 r).2 e hside) pos_e
        have hpos_val : (flatEquiv (seamOrderedW D numCols hD (col h) c' (p6a_vPres hostOf locIdx h)
            (p6a_Q_loc R adj col hostOf locIdx inBundleW h)) ⟨ab_e, ⟨k, by
              have hsw := congrFun (p6a_seam_symm hD R adj hadj_symm col hcol hostOf locIdx inBundleW hbw_symm e h (hostOf u) (Or.inl ⟨rfl, rfl⟩)) ab_e
              rw [← hh'.2]; change k < _; rw [hsw]; change k < fS_e ab_e; rw [hfab_e]; exact hku⟩⟩).1 = pos_e.1 := by
          simp only [pos_e, Fin.val_cast]
          change prefSum (seamOrderedW D numCols hD (col h) c' (p6a_vPres hostOf locIdx h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)) ab_e + k =
            prefSum fS_e ab_e + k
          unfold prefSum; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hh'.2]
        have hab_eq : ab_e = if (col e.1.1).1 < (col e.1.2).1 then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v) := by
          dsimp only [ab_e, e]; rw [hh'.2, hv.2, hu.2]
        trans (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp pos_e)
        · have hsm := p6a_bitsSeam_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e v u sp k hv.1 rfl hku
          have hpeq : pos_e = Fin.cast hS_e (flatEquiv fS_e ⟨if (col e.1.1).1 < (col e.1.2).1 then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v), ⟨k, by rw [← hab_eq, hfab_e]; exact hku⟩⟩) := by
            apply Fin.ext; simp only [pos_e, Fin.val_cast]
            exact congrArg (fun x => prefSum fS_e x + k) hab_eq
          rw [hpeq]; exact hsm.symm
        · rw [← hdec_e]; exact congrArg (Classical.choose (hdec ⟨1 + 100 * D + r.1, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hpos_val.symm))
      · let e : p6a_SeamIdx adj := ⟨(hostOf u, h), hgt_h, hadj_symm _ _ ▸ hadj_hh'⟩
        have hside : (e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
            (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1)) :=
          Or.inr ⟨rfl, by simpa [e, hh'.2] using hr⟩
        have hq := hq_agree.2.2.2 e r hside
        let fS_e := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
          (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
        have hS_e : (∑ x, fS_e x) = p6a_qSeam R adj hostOf inBundleW e := by
          rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
        have hsw_fn := p6a_seam_symm hD R adj hadj_symm col hcol hostOf locIdx inBundleW hbw_symm e h (hostOf u) (Or.inr ⟨rfl, rfl⟩)
        have hfab_e : fS_e ab_e = inBundleW v u / R := by
          have hfeq := congrFun hsw_fn ab_e
          change seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1) (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1) ab_e = _
          rw [← hfeq, hh'.2]; dsimp only [seamOrderedW, ab_e]
          by_cases hlt : (col h).1 < c'.1
          · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply, if_pos hi]; simp [p6a_Q_loc, p6a_bwLoc, hvi, hv.1, hnb, hvj]
          · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply, if_pos hi]; simp [p6a_Q_loc, p6a_bwLoc, hvi, hv.1, hnb, hvj]
        let pos_e : Fin (p6a_qSeam R adj hostOf inBundleW e) := Fin.cast hS_e (flatEquiv fS_e ⟨ab_e, ⟨k, by rw [hfab_e]; exact hku⟩⟩)
        have hdec_e := hbitsAt_enc ⟨1 + 100 * D + r.1, by omega⟩ _ hq _ ((hcell_agree.2.2.2 r).2 e hside) pos_e
        have hpos_val : (flatEquiv (seamOrderedW D numCols hD (col h) c' (p6a_vPres hostOf locIdx h)
            (p6a_Q_loc R adj col hostOf locIdx inBundleW h)) ⟨ab_e, ⟨k, by
              rw [← hh'.2, congrFun hsw_fn ab_e]; change k < fS_e ab_e; rw [hfab_e]; exact hku⟩⟩).1 = pos_e.1 := by
          simp only [pos_e, Fin.val_cast]
          change prefSum (seamOrderedW D numCols hD (col h) c' (p6a_vPres hostOf locIdx h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)) ab_e + k =
            prefSum fS_e ab_e + k
          unfold prefSum; congr 1; refine Finset.sum_congr rfl fun x _ => by rw [← hh'.2]; exact congrFun hsw_fn x
        have hab_eq : ab_e = if (col e.1.1).1 < (col e.1.2).1 then locPairEquiv D hD (locIdx u, locIdx v) else locPairEquiv D hD (locIdx v, locIdx u) := by
          dsimp only [ab_e, e]; rw [hv.2, hu.2]
          by_cases hlt : (col h).1 < c'.1
          · have hnot' : ¬ (col (hostOf u)).1 < (col h).1 := by rw [hh'.2]; omega
            rw [if_pos hlt, if_neg hnot']
          · have hlt' : (col (hostOf u)).1 < (col h).1 := by
              have hlt0 : ¬ (col h).1 < (col (hostOf u)).1 := by rw [hh'.2]; exact hlt
              omega
            rw [if_neg hlt, if_pos hlt']
        trans (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp pos_e)
        · have hsm := p6a_bitsSeam_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e u v sp k rfl hv.1 (hbw_symm v u ▸ hku)
          have hpeq : pos_e = Fin.cast hS_e (flatEquiv fS_e ⟨if (col e.1.1).1 < (col e.1.2).1 then locPairEquiv D hD (locIdx u, locIdx v) else locPairEquiv D hD (locIdx v, locIdx u), ⟨k, by rw [← hab_eq, hfab_e]; exact hku⟩⟩) := by
            apply Fin.ext; simp only [pos_e, Fin.val_cast]
            exact congrArg (fun x => prefSum fS_e x + k) hab_eq
          rw [hpeq, hsm]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
          · rw [dif_pos hvu, dif_neg (by omega)]
          · rw [dif_neg (by omega), dif_pos huv]
        · rw [← hdec_e]; exact congrArg (Classical.choose (hdec ⟨1 + 100 * D + r.1, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hpos_val.symm))

private lemma p6a_on_image_vertBulk {D numCols numHost nExt numVerts numIntEdges : ℕ}
    (hD : 1 ≤ D) (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (R : ℕ) (hR : 1 ≤ R)
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (deg : Fin numVerts → ℕ) (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (extDeg : Fin numVerts → ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (hdeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (hvExt_spec : ∀ v (p : Fin (deg v)) (hp : p.1 < extDeg v), wire v p = Sum.inr (vExtBit v ⟨p.1, hp⟩))
    (eEquiv : Fin numIntEdges ≃ Σ p : p6a_PairIdx numVerts, Fin (inBundleW p.1.1 p.1.2))
    (heEquiv : ∀ (v u : Fin numVerts) (j : ℕ) (hj : j < inBundleW v u) (pv : Fin (deg v)),
      pv.1 = extDeg v +
        (∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + j →
      ∃ e : Fin numIntEdges, wire v pv = Sum.inl e ∧
        ((hvu : v.1 < u.1) → eEquiv e = ⟨⟨(v, u), hvu⟩, ⟨j, hj⟩⟩) ∧
        ((huv : u.1 < v.1) → eEquiv e = ⟨⟨(u, v), huv⟩, ⟨j, hbw_symm v u ▸ hj⟩⟩))
    (assignRem : p6a_RemIdx R inBundleW → Bool)
    (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool)
    (assignInt : Fin numIntEdges → Bool)
    (hIntBulk : ∀ (e : Fin numIntEdges) (p : p6a_PairIdx numVerts) (j : Fin (inBundleW p.1.1 p.1.2))
      (hlt : j.1 < (inBundleW p.1.1 p.1.2 / R) * R),
      eEquiv e = ⟨p, j⟩ →
      assignInt e = assignBulk ⟨j.1 % R, Nat.mod_lt _ (by omega)⟩ ⟨p, ⟨j.1 / R, (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩⟩)
    (hIntRem : ∀ (e : Fin numIntEdges) (p : p6a_PairIdx numVerts) (j : Fin (inBundleW p.1.1 p.1.2))
      (hge : ¬ j.1 < (inBundleW p.1.1 p.1.2 / R) * R),
      eEquiv e = ⟨p, j⟩ →
      assignInt e = assignRem ⟨p, ⟨j.1 - (inBundleW p.1.1 p.1.2 / R) * R, by
        have _ := j.2; have h2 := Nat.div_add_mod (inBundleW p.1.1 p.1.2) R; rw [Nat.mul_comm R] at h2; omega⟩⟩)
    (v : Fin numVerts) (table_v : (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool) :
    part6a_locVertBulk D numCols hD hOfQ encOfQ K R (deg v) (extDeg v)
      (p6a_bwLoc adj col hostOf locIdx inBundleW v) table_v
      (fun p => x (vExtBit v p))
      (fun q => assignRem (p6a_vRemEdge hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl v q))
      (fun sp => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp)) =
    table_v (fun p => Sum.elim assignInt x (wire v p)) := by
  dsimp only [part6a_locVertBulk]
  have hdec_v : ∀ sp : Fin R, ∃ bits, encOfQ _ bits =
      encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp) :=
    fun sp => ⟨_, rfl⟩
  rw [dif_pos hdec_v]
  congr 1; funext p
  by_cases hp : p.1 < extDeg v
  · rw [dif_pos hp, hvExt_spec v p hp]; rfl
  · rw [dif_neg hp]
    let fAll : Fin (numCols * (100 * D)) → ℕ := fun k =>
      let cj := (cjEquiv D numCols hD).symm k; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2
    have hsum_bw := sum_bwLoc_eq adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj v id rfl
    have hAllSum : (∑ k, fAll k) = ∑ u : Fin numVerts, inBundleW v u :=
      (sum_cj_eq hD (p6a_bwLoc adj col hostOf locIdx inBundleW v)).trans hsum_bw
    have hint : p.1 - extDeg v < ∑ k, fAll k := by rw [hAllSum]; have := p.2; have := hdeg v; omega
    rw [dif_pos hint]
    let kj := (flatEquiv fAll).symm ⟨p.1 - extDeg v, hint⟩
    let cj := (cjEquiv D numCols hD).symm kj.1
    have hpos_bw : 0 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 :=
      Nat.pos_of_ne_zero fun h0 => by have hkj : kj.2.1 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 := kj.2.2; omega
    cases h1 : p6a_nbrOf adj col (hostOf v) cj.1 with
    | none => dsimp only [p6a_bwLoc] at hpos_bw; simp only [h1] at hpos_bw; omega
    | some h' =>
      cases h2 : p6a_vertAt hostOf locIdx h' cj.2 with
      | none => dsimp only [p6a_bwLoc] at hpos_bw; simp only [h1, h2] at hpos_bw; omega
      | some u =>
        have hh' := p6a_nbrOf_some adj col (hostOf v) cj.1 h' h1
        have hu := p6a_vertAt_some hostOf locIdx h' cj.2 u h2
        have hlt_u : kj.2.1 < inBundleW v u := by
          let n := kj.2.1
          have hkj : n < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 := kj.2.2
          have hbw : p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 = inBundleW v u := by
            dsimp only [p6a_bwLoc]; simp only [h1, h2]
          rw [hbw] at hkj; exact hkj
        have hp_canon : p.1 = extDeg v +
            (∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
              (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') + kj.2.1 := by
          have hflat_eq : prefSum fAll kj.1 + kj.2.1 = p.1 - extDeg v :=
            congrArg Fin.val ((flatEquiv fAll).apply_symm_apply ⟨p.1 - extDeg v, hint⟩)
          have hkj1 : kj.1.1 = (col (hostOf u)).1 * (100 * D) + (locIdx u).1 := by
            have hval : ((cjEquiv D numCols hD).symm kj.1).1.1 * (100 * D) +
                ((cjEquiv D numCols hD).symm kj.1).2.1 = kj.1.1 :=
              congrArg Fin.val ((cjEquiv D numCols hD).apply_symm_apply kj.1)
            have hc1 : ((cjEquiv D numCols hD).symm kj.1).1 = col (hostOf u) := by
              change cj.1 = col (hostOf u); rw [hu.1, hh'.2]
            have hc2 : ((cjEquiv D numCols hD).symm kj.1).2 = locIdx u := hu.2.symm
            rw [hc1, hc2] at hval; exact hval.symm
          have hpref_eq : prefSum fAll kj.1 =
              ∑ u' ∈ Finset.univ.filter (fun u' =>
                (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u' := by
            let f_filt (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
              if c.1 * (100 * D) + j.1 < kj.1.1 then p6a_bwLoc adj col hostOf locIdx inBundleW v c j else 0
            have hL : prefSum fAll kj.1 = ∑ c : Fin numCols, ∑ j : Fin (100 * D), f_filt c j := by
              dsimp only [prefSum, fAll]
              rw [Finset.sum_filter, ← sum_cj_eq hD f_filt]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk_eq : ((cjEquiv D numCols hD).symm k).1.1 * (100 * D) +
                  ((cjEquiv D numCols hD).symm k).2.1 = k.1 :=
                congrArg Fin.val ((cjEquiv D numCols hD).apply_symm_apply k)
              dsimp only [f_filt]; rw [hk_eq]
            rw [hL, ← Fintype.sum_prod_type (f := fun p : Fin numCols × Fin (100 * D) => f_filt p.1 p.2)]
            let S_lt := Finset.univ.filter fun u' : Fin numVerts =>
              0 < inBundleW v u' ∧ (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < kj.1.1
            have hR' : (∑ u' ∈ Finset.univ.filter (fun u' =>
                (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u') = ∑ u' ∈ S_lt, inBundleW v u' := by
              rw [← hkj1]; symm
              refine Finset.sum_subset (fun x hx => by
                simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2) ?_
              intro x hx hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
              have := not_lt.mp (fun h => hnot h hx); omega
            rw [hR']
            let φ : Fin numVerts → Fin numCols × Fin (100 * D) := fun u' => (col (hostOf u'), locIdx u')
            have hφ_inj : ∀ u₁ ∈ S_lt, ∀ u₂ ∈ S_lt, φ u₁ = φ u₂ → u₁ = u₂ := by
              intro u₁ hu₁ u₂ hu₂ heq
              have h1' := (Finset.mem_filter.mp hu₁).2.1; have h2' := (Finset.mem_filter.mp hu₂).2.1
              have hh := p6a_nbr_uniq adj hadj_symm col hcol (hostOf v) _ _
                (by rcases hbw_adj v u₁ h1' with h | h; exact Or.inl h.symm; exact Or.inr h)
                (by rcases hbw_adj v u₂ h2' with h | h; exact Or.inl h.symm; exact Or.inr h)
                (congrArg Prod.fst heq)
              exact hloc_inj u₁ u₂ hh (congrArg Prod.snd heq)
            rw [← Finset.sum_subset (Finset.subset_univ (S_lt.image φ))]
            · rw [Finset.sum_image hφ_inj]
              refine Finset.sum_congr rfl fun u' hu' => ?_
              have hsp := (Finset.mem_filter.mp hu').2
              have hadj_u' : hostOf u' = hostOf v ∨ adj (hostOf v) (hostOf u') = true := by
                rcases hbw_adj v u' hsp.1 with h | h; exact Or.inl h.symm; exact Or.inr h
              dsimp only [f_filt, φ, p6a_bwLoc]; rw [if_pos hsp.2]
              simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u') hadj_u', p6a_vertAt_eq hostOf locIdx hloc_inj u']
            · intro p' _ hnot
              dsimp only [f_filt]; split_ifs with hlt'
              · dsimp only [p6a_bwLoc]
                cases hb1 : p6a_nbrOf adj col (hostOf v) p'.1 with
                | none => rfl
                | some h'' =>
                  dsimp only
                  cases hb2 : p6a_vertAt hostOf locIdx h'' p'.2 with
                  | none => rfl
                  | some u' =>
                    dsimp only
                    by_cases hpos' : 0 < inBundleW v u'
                    · exfalso; apply hnot
                      have hh'' := p6a_nbrOf_some adj col (hostOf v) p'.1 h'' hb1
                      have hu'' := p6a_vertAt_some hostOf locIdx h'' p'.2 u' hb2
                      exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos',
                        by rw [hu''.1, hh''.2, hu''.2]; exact hlt'⟩,
                        Prod.ext (by dsimp only [φ]; rw [hu''.1, hh''.2]) hu''.2⟩
                    · omega
              · rfl
          omega
        obtain ⟨e, hwe, hvu_eq, huv_eq⟩ := heEquiv v u kj.2.1 hlt_u p hp_canon
        rw [hwe]; dsimp only [Sum.elim]
        have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hlt_u; omega
        have hfk_all : fAll kj.1 = inBundleW v u := by
          change p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 = inBundleW v u
          dsimp only [p6a_bwLoc]; simp only [h1, h2]
        have hRpos : 0 < R := Nat.lt_of_lt_of_le Nat.zero_lt_one hR
        by_cases hbulk : kj.2.1 < (fAll kj.1 / R) * R
        · rw [dif_pos ⟨hRpos, hbulk⟩]
          have hsp_eq : Classical.choose (hdec_v ⟨kj.2.1 % R, Nat.mod_lt _ hRpos⟩) =
              p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v ⟨kj.2.1 % R, Nat.mod_lt _ hRpos⟩ :=
            (encOfQ _).injective (Classical.choose_spec (hdec_v _))
          rw [hsp_eq]
          have hkj_eq : kj.1 = cjEquiv D numCols hD (col (hostOf u), locIdx u) := by
            rw [← (cjEquiv D numCols hD).apply_symm_apply kj.1]
            congr 1; exact Prod.ext (by change cj.1 = col (hostOf u); rw [hu.1, hh'.2]) hu.2.symm
          have hbulk_vu : kj.2.1 < (inBundleW v u / R) * R := by rw [← hfk_all]; exact hbulk
          have hqj_lt : kj.2.1 / R < inBundleW v u / R := (Nat.div_lt_iff_lt_mul hRpos).mpr hbulk_vu
          have hpos_val := p6a_bitsV_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl hbw_adj
            assignBulk v u ⟨kj.2.1 % R, Nat.mod_lt _ hRpos⟩ (kj.2.1 / R) hqj_lt
          have hcast_eq : Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R)
              (flatEquiv (fun k => fAll k / R) ⟨kj.1, ⟨kj.2.1 / R, (Nat.div_lt_iff_lt_mul hRpos).mpr hbulk⟩⟩) =
              Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j / R)
                (flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R)
                  ⟨cjEquiv D numCols hD (col (hostOf u), locIdx u), ⟨kj.2.1 / R, by
                    dsimp only; rw [Equiv.symm_apply_apply]; dsimp only [p6a_bwLoc]
                    simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u)
                      (by rcases hh'.1 with h0 | h0; exact Or.inl (hu.1.trans h0); exact Or.inr (hu.1.symm ▸ h0)),
                      p6a_vertAt_eq hostOf locIdx hloc_inj u]; exact hqj_lt⟩⟩) := by
            apply Fin.ext; simp only [Fin.val_cast]
            let n := kj.2.1
            change prefSum (fun k => fAll k / R) kj.1 + n / R =
              prefSum (fun k => fAll k / R) (cjEquiv D numCols hD (col (hostOf u), locIdx u)) + n / R
            rw [hkj_eq]
          rw [hcast_eq, hpos_val]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
          · rw [dif_pos hvu]
            exact (hIntBulk e ⟨(v, u), hvu⟩ ⟨kj.2.1, hlt_u⟩ hbulk_vu (hvu_eq hvu)).symm
          · rw [dif_neg (by omega)]
            have hbulk' : kj.2.1 < (inBundleW u v / R) * R := by rw [hbw_symm]; exact hbulk_vu
            exact (hIntBulk e ⟨(u, v), huv⟩ ⟨kj.2.1, hbw_symm v u ▸ hlt_u⟩ hbulk' (huv_eq huv)).symm
        · rw [dif_neg (fun h => hbulk h.2), dif_pos hRpos]
          have hnot_vu : ¬ kj.2.1 < (inBundleW v u / R) * R := by rw [← hfk_all]; exact hbulk
          have hge_f : (fAll kj.1 / R) * R ≤ kj.2.1 := Nat.le_of_not_lt hbulk
          have hge_vu : (inBundleW v u / R) * R ≤ kj.2.1 := Nat.le_of_not_lt hnot_vu
          have hrem_eq : p6a_vRemEdge hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl v
              (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R)
                (flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R,
                  Nat.sub_lt_left_of_lt_add hge_f (by rw [Nat.mul_comm (fAll kj.1 / R) R, Nat.div_add_mod]; exact kj.2.2)⟩⟩)) =
              if hvu : v.1 < u.1 then ⟨⟨(v, u), hvu⟩, ⟨kj.2.1 - (inBundleW v u / R) * R,
                Nat.sub_lt_left_of_lt_add hge_vu (by rw [Nat.mul_comm (inBundleW v u / R) R, Nat.div_add_mod]; exact hlt_u)⟩⟩
              else ⟨⟨(u, v), by have hne' : v.1 ≠ u.1 := Fin.val_ne_of_ne hne_vu; dsimp only; omega⟩,
                ⟨kj.2.1 - (inBundleW u v / R) * R,
                  Nat.sub_lt_left_of_lt_add (by rw [hbw_symm]; exact hge_vu)
                    (by rw [Nat.mul_comm (inBundleW u v / R) R, Nat.div_add_mod, hbw_symm]; exact hlt_u)⟩⟩ := by
            dsimp only [p6a_vRemEdge]
            have hrem_lt : kj.2.1 - (fAll kj.1 / R) * R < fAll kj.1 % R :=
              Nat.sub_lt_left_of_lt_add hge_f (by rw [Nat.mul_comm (fAll kj.1 / R) R, Nat.div_add_mod]; exact kj.2.2)
            have hcast_r : Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R).symm
                (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R)
                  (flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩)) =
                flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩ := Fin.ext (by simp)
            have hkj_r : (flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R)).symm
                (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R).symm
                  (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R)
                    (flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩))) =
                ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩ := by
              change (flatEquiv (fun k => fAll k % R)).symm _ = _; rw [hcast_r, Equiv.symm_apply_apply]
            have hkj_r1 : ((flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R)).symm
                (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R).symm
                  (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R)
                    (flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩)))).1 = kj.1 := congrArg Sigma.fst hkj_r
            have hkj_r2 : ((flatEquiv (fun x => let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 % R)).symm
                (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R).symm
                  (Fin.cast (sum_cj_eq hD fun c' j => p6a_bwLoc adj col hostOf locIdx inBundleW v c' j % R)
                    (flatEquiv (fun k => fAll k % R) ⟨kj.1, ⟨kj.2.1 - (fAll kj.1 / R) * R, hrem_lt⟩⟩)))).2.1 = kj.2.1 - (fAll kj.1 / R) * R :=
              congrArg (fun p : Σ x, Fin (fAll x % R) => p.2.1) hkj_r
            split
            · rename_i hs1; exfalso; rw [hkj_r1] at hs1; change p6a_nbrOf adj col (hostOf v) cj.1 = none at hs1; rw [h1] at hs1; cases hs1
            · rename_i h'' hs1
              have hh'' : h'' = h' := by rw [hkj_r1] at hs1; change p6a_nbrOf adj col (hostOf v) cj.1 = some h'' at hs1; rw [h1] at hs1; exact Option.some.inj hs1.symm
              split
              · rename_i hs2; exfalso; rw [hkj_r1, hh''] at hs2; change p6a_vertAt hostOf locIdx h' cj.2 = none at hs2; rw [h2] at hs2; cases hs2
              · rename_i u'' hs2
                have hu'' : u'' = u := by rw [hkj_r1, hh''] at hs2; change p6a_vertAt hostOf locIdx h' cj.2 = some u'' at hs2; rw [h2] at hs2; exact Option.some.inj hs2.symm
                subst u''
                by_cases hvu : v.1 < u.1
                · rw [dif_pos hvu, dif_pos hvu]
                  refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; rw [hkj_r2]; exact congrArg (fun n => kj.2.1 - n / R * R) hfk_all)))
                · rw [dif_neg hvu, dif_neg hvu]
                  refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; rw [hkj_r2]; exact congrArg (fun n => kj.2.1 - n / R * R) (hfk_all.trans (hbw_symm v u)))))
          rw [hrem_eq]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
          · rw [dif_pos hvu]
            exact (hIntRem e ⟨(v, u), hvu⟩ ⟨kj.2.1, hlt_u⟩ hnot_vu (hvu_eq hvu)).symm
          · rw [dif_neg (by omega)]
            have hnot' : ¬ kj.2.1 < (inBundleW u v / R) * R := by rw [hbw_symm]; exact hnot_vu
            exact (hIntRem e ⟨(u, v), huv⟩ ⟨kj.2.1, hbw_symm v u ▸ hlt_u⟩ hnot' (huv_eq huv)).symm

private lemma p6a_off_image_vanish {D g numCols numHost nExt numVerts : ℕ}
    (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (R : ℕ)
    (adj : Fin numHost → Fin numHost → Bool)
    (hadj_symm : ∀ u v, adj u v = adj v u) (hadj_irrefl : ∀ u, adj u u = false)
    (hadj_deg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (deg : Fin numVerts → ℕ) (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D)) (isAnchor : Fin numVerts → Bool)
    (extDeg : Fin numVerts → ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u) (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool)
    (assignRem : p6a_RemIdx R inBundleW → Bool)
    (I_seam : ∀ e : p6a_SeamIdx adj, Fin R → StrictPart (hOfQ (p6a_qSeam R adj hostOf inBundleW e)))
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (p6a_qV R adj col hostOf locIdx inBundleW v)))
    (hv_nz : ∀ v : Fin numVerts,
      part6a_locVertBulk D numCols hD hOfQ encOfQ K R (deg v) (extDeg v)
        (p6a_bwLoc adj col hostOf locIdx inBundleW v) (tables v)
        (fun p => x (vExtBit v p))
        (fun q => assignRem (p6a_vRemEdge hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl v q))
        (I_vert v) ≠ 0)
    (hf_nz : ∀ h sp,
      part6a_locForm D g numCols hD hOfQ encOfQ K (col h) (p6a_nbrPres adj col h)
        (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
        (p6a_Q_loc R adj col hostOf locIdx inBundleW h)
        (p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
          hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp) ≠ 0) :
    ∃ assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool,
      I_seam = (fun e sp => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp)) ∧
      I_vert = (fun v sp => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp)) := by
  have hdecV : ∀ v sp, ∃ bits, encOfQ _ bits = I_vert v sp := by
    intro v sp; have hnz := hv_nz v; dsimp only [part6a_locVertBulk] at hnz
    by_contra hnone; rw [dif_neg (fun h => hnone (h sp))] at hnz; exact hnz rfl
  have hdecCell : ∀ h sp s, ∃ bits, encOfQ _ bits =
      p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
        hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp s := by
    intro h sp s; have hnz := hf_nz h sp; dsimp only [part6a_locForm] at hnz
    by_contra hnone; rw [dif_neg (fun h => hnone (h s))] at hnz; exact hnz rfl
  let bV (v : Fin numVerts) (sp : Fin R) : Fin (p6a_qV R adj col hostOf locIdx inBundleW v) → Bool :=
    Classical.choose (hdecV v sp)
  have hbV_eq : ∀ v sp, encOfQ _ (bV v sp) = I_vert v sp := fun v sp => Classical.choose_spec (hdecV v sp)
  let fBulkV (v : Fin numVerts) : Fin (numCols * (100 * D)) → ℕ := fun k =>
    let cj := (cjEquiv D numCols hD).symm k; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R
  have hBulkVSum (v : Fin numVerts) : (∑ k, fBulkV v k) = p6a_qV R adj col hostOf locIdx inBundleW v :=
    sum_cj_eq hD (fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R)
  let assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool := fun sp ⟨⟨⟨v, u⟩, _⟩, k⟩ =>
    let idx := cjEquiv D numCols hD (col (hostOf u), locIdx u)
    have hpos_bw : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by
      let k1 := k.1; have hk2 : k1 < inBundleW v u / R := k.2; rw [h0, Nat.zero_div] at hk2; omega
    have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hpos_bw with h | h; exact Or.inl h.symm; exact Or.inr h
    have hfk : fBulkV v idx = inBundleW v u / R := by
      dsimp only [fBulkV, idx, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
      simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
    bV v sp (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k.1, hfk.symm ▸ k.2⟩⟩))
  have hgen_enc : ∀ (q₁ q₂ : ℕ) (he : q₁ = q₂) (g₁ : Fin q₁ → Bool) (g₂ : Fin q₂ → Bool),
      (encOfQ q₁ g₁).1 = (encOfQ q₂ g₂).1 → ∀ p : Fin q₂, g₁ (Fin.cast he.symm p) = g₂ p := by
    rintro q₁ _ rfl g₁ g₂ hg p; exact congrFun ((encOfQ q₁).injective (Subtype.ext hg)) p
  have hcell_ok : ∀ h sp,
      (∀ (v u : Fin numVerts) (k : ℕ) (hk : k < inBundleW v u / R),
        ∀ (hv : hostOf v = h) (hu : hostOf u = h),
        let idx1 := cjEquiv D numCols hD (col (hostOf u), locIdx u)
        let idx2 := cjEquiv D numCols hD (col (hostOf v), locIdx v)
        have h1 : fBulkV v idx1 = inBundleW v u / R := by
          dsimp only [fBulkV, idx1, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
          simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) (Or.inl (hu.trans hv.symm)), p6a_vertAt_eq hostOf locIdx hloc_inj u]
        have h2 : fBulkV u idx2 = inBundleW u v / R := by
          dsimp only [fBulkV, idx2, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
          simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf u) (hostOf v) (Or.inl (hv.trans hu.symm)), p6a_vertAt_eq hostOf locIdx hloc_inj v]
        bV v sp (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx1, ⟨k, h1.symm ▸ hk⟩⟩)) =
        bV u sp (Fin.cast (hBulkVSum u) (flatEquiv (fBulkV u) ⟨idx2, ⟨k, h2.symm ▸ (hbw_symm v u ▸ hk)⟩⟩))) ∧
      (∀ (e : p6a_SeamIdx adj) (r : Fin g),
        ((e.1.1 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.2)) ∨
         (e.1.2 = h ∧ part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col e.1.1))) →
        ∃ bitsS : Fin (p6a_qSeam R adj hostOf inBundleW e) → Bool, encOfQ _ bitsS = I_seam e sp ∧
          ∀ (v u : Fin numVerts) (k : ℕ) (hk : k < inBundleW v u / R),
            ∀ (hvu_e : (hostOf v = e.1.1 ∧ hostOf u = e.1.2) ∨ (hostOf v = e.1.2 ∧ hostOf u = e.1.1)),
            hostOf v = h →
            let idx := cjEquiv D numCols hD (col (hostOf u), locIdx u)
            have hfk : fBulkV v idx = inBundleW v u / R := by
              have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
                have hpos : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at hk; omega
                rcases hbw_adj v u hpos with hh | hh; exact Or.inl hh.symm; exact Or.inr hh
              dsimp only [fBulkV, idx, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
              simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
            let fS_e := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
              (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
            have hS_e : (∑ x, fS_e x) = p6a_qSeam R adj hostOf inBundleW e := by
              rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
            let ab_e : Fin ((100 * D) * (100 * D)) :=
              if (col (hostOf v)).1 < (col (hostOf u)).1 then locPairEquiv D hD (locIdx v, locIdx u)
              else locPairEquiv D hD (locIdx u, locIdx v)
            have hfab_e : fS_e ab_e = inBundleW v u / R := by
              have hother : (e.1.1 = hostOf v ∧ e.1.2 = hostOf u) ∨ (e.1.1 = hostOf u ∧ e.1.2 = hostOf v) := by
                rcases hvu_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1.symm, h2.symm⟩
                · exact Or.inr ⟨h2.symm, h1.symm⟩
              have hsw := congrFun (p6a_seam_symm hD R adj hadj_symm col hcol hostOf locIdx inBundleW hbw_symm e (hostOf v) (hostOf u) hother) ab_e
              change seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1) (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1) ab_e = _
              rw [← hsw]
              have hadj_vu : adj (hostOf v) (hostOf u) = true := by
                rcases hother with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact e.2.2
                · rw [← h1, ← h2]; exact hadj_symm _ _ ▸ e.2.2
              dsimp only [seamOrderedW, ab_e]
              by_cases hlt : (col (hostOf v)).1 < (col (hostOf u)).1
              · rw [if_pos hlt, if_pos hlt, Equiv.symm_apply_apply]
                simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, p6a_vertAt_eq hostOf locIdx hloc_inj v,
                  p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) (Or.inr hadj_vu), p6a_vertAt_eq hostOf locIdx hloc_inj u]
              · rw [if_neg hlt, if_neg hlt, Equiv.symm_apply_apply]
                simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, p6a_vertAt_eq hostOf locIdx hloc_inj v,
                  p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) (Or.inr hadj_vu), p6a_vertAt_eq hostOf locIdx hloc_inj u]
            bV v sp (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)) =
            bitsS (Fin.cast hS_e (flatEquiv fS_e ⟨ab_e, ⟨k, hfab_e.symm ▸ hk⟩⟩))) := by
    intro h sp
    have hq_agree := p6a_hq_agree hD hg R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm h
    have hcell_agree := p6a_hcell_agree hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
      hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp
    have hnz := hf_nz h sp; dsimp only [part6a_locForm] at hnz
    rw [dif_pos (hdecCell h sp)] at hnz
    have hok := of_not_not fun hn => hnz (if_neg hn)
    have hvBit_eq_bV : ∀ (v u : Fin numVerts) (k : ℕ) (hk : k < inBundleW v u / R)
        (hv : hostOf v = h) (hadj_u : hostOf u = h ∨ adj h (hostOf u) = true),
        have hQlt : k < p6a_Q_loc R adj col hostOf locIdx inBundleW h (locIdx v) (col (hostOf u)) (locIdx u) := by
          have hvi : p6a_vertAt hostOf locIdx h (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
          dsimp only [p6a_Q_loc, p6a_bwLoc]
          simp only [hvi, hv, p6a_nbrOf_eq adj hadj_symm col hcol h (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]; exact hk
        let fV (i : Fin (100 * D)) : Fin (numCols * (100 * D)) → ℕ := fun x =>
          let p := (cjEquiv D numCols hD).symm x; p6a_Q_loc R adj col hostOf locIdx inBundleW h i p.1 p.2
        let hV_sum (i : Fin (100 * D)) : (∑ x, fV i x) = ∑ c', ∑ j, p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j :=
          sum_cj_eq hD (fun c' j => p6a_Q_loc R adj col hostOf locIdx inBundleW h i c' j)
        let idx := cjEquiv D numCols hD (col (hostOf u), locIdx u)
        have hfkV : fV (locIdx v) idx = p6a_Q_loc R adj col hostOf locIdx inBundleW h (locIdx v) (col (hostOf u)) (locIdx u) := by
          dsimp only [fV]; rw [Equiv.symm_apply_apply]
        let flatPos : Fin (∑ c', ∑ j, p6a_Q_loc R adj col hostOf locIdx inBundleW h (locIdx v) c' j) :=
          Fin.cast (hV_sum (locIdx v)) (flatEquiv (fV (locIdx v)) ⟨idx, ⟨k, hfkV.symm ▸ hQlt⟩⟩)
        have hfk : fBulkV v idx = inBundleW v u / R := by
          dsimp only [fBulkV, idx, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
          simp only [hv, p6a_nbrOf_eq adj hadj_symm col hcol h (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
        (if hi : p6a_vPres hostOf locIdx h (locIdx v) = true ∧ p6a_vAnc hostOf locIdx isAnchor h (locIdx v) = false then
          Classical.choose (hdecCell h sp ⟨1 + (locIdx v).1, by omega⟩) (Fin.cast (by
            unfold part6a_locQ; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
            have hsub : (⟨1 + (locIdx v).1 - 1, by omega⟩ : Fin (100 * D)) = locIdx v := Fin.ext (by dsimp; omega)
            rw [hsub, if_pos hi]) flatPos)
        else if hanc : ∃ i0 : Fin (100 * D), p6a_vPres hostOf locIdx h i0 = true ∧ p6a_vAnc hostOf locIdx isAnchor h i0 = true then
          if heq : locIdx v = Classical.choose hanc then
            Classical.choose (hdecCell h sp ⟨0, by omega⟩) (Fin.cast (by
              unfold part6a_locQ; dsimp only; rw [dif_pos rfl, dif_pos hanc, heq]) flatPos)
          else false
        else false) =
        bV v sp (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)) := by
      intro v u k hk hv hadj_u hQlt fV hV_sum idx hfkV flatPos hfk
      have hvi : p6a_vertAt hostOf locIdx h (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
      have hQ_eq : p6a_Q_loc R adj col hostOf locIdx inBundleW h (locIdx v) =
          fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R := by funext c' j'; simp [p6a_Q_loc, hvi]
      have hpos_val : flatPos.1 = (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩)).1 := by
        simp only [flatPos, Fin.val_cast]
        change prefSum (fV (locIdx v)) idx + k = prefSum (fBulkV v) idx + k
        congr 1; congr 1; funext x; dsimp only [fV, fBulkV]; rw [hQ_eq]
      by_cases ha : isAnchor v = false
      · have hi : p6a_vPres hostOf locIdx h (locIdx v) = true ∧ p6a_vAnc hostOf locIdx isAnchor h (locIdx v) = false := by
          simp [p6a_vPres, p6a_vAnc, hvi, ha]
        rw [dif_pos hi]
        have hq := hq_agree.2.2.1 v hv ha
        have hcell_eq : (p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
            hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp ⟨1 + (locIdx v).1, by omega⟩).1 = (encOfQ _ (bV v sp)).1 := by
          rw [hbV_eq]; exact (hcell_agree.2.2.1 (locIdx v)).1 v hv rfl ha
        have hdec_v := hgen_enc _ _ hq (Classical.choose (hdecCell h sp ⟨1 + (locIdx v).1, by omega⟩)) (bV v sp)
          (by rw [Classical.choose_spec (hdecCell h sp _), hcell_eq])
          (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩))
        rw [← hdec_v]; exact congrArg (Classical.choose (hdecCell h sp ⟨1 + (locIdx v).1, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hpos_val))
      · have ha' : isAnchor v = true := Bool.eq_true_of_not_eq_false ha
        have hnot_hi : ¬ (p6a_vPres hostOf locIdx h (locIdx v) = true ∧ p6a_vAnc hostOf locIdx isAnchor h (locIdx v) = false) := by
          simp [p6a_vAnc, hvi, ha']
        have hanc : ∃ i0 : Fin (100 * D), p6a_vPres hostOf locIdx h i0 = true ∧ p6a_vAnc hostOf locIdx isAnchor h i0 = true :=
          ⟨locIdx v, by simp [p6a_vPres, p6a_vAnc, hvi, ha']⟩
        have heq_i : locIdx v = Classical.choose hanc := by
          have hsp := Classical.choose_spec hanc
          cases hopt : p6a_vertAt hostOf locIdx h (Classical.choose hanc) with
          | none => exfalso; have hsp1 := hsp.1; dsimp only [p6a_vPres] at hsp1; rw [hopt] at hsp1; simp at hsp1
          | some w =>
            have hw := p6a_vertAt_some hostOf locIdx h _ w hopt
            have hwv : w = v := (hanc_uniq v w ha' (hv.trans hw.1.symm)).symm
            rw [← hwv, hw.2]
        rw [dif_neg hnot_hi, dif_pos hanc, dif_pos heq_i]
        have hq := hq_agree.1 v hv ha'
        have hcell_eq : (p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
            hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp ⟨0, by omega⟩).1 = (encOfQ _ (bV v sp)).1 := by
          rw [hbV_eq]; exact hcell_agree.1 v hv ha'
        have hdec_v := hgen_enc _ _ hq (Classical.choose (hdecCell h sp ⟨0, by omega⟩)) (bV v sp)
          (by rw [Classical.choose_spec (hdecCell h sp _), hcell_eq])
          (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx, ⟨k, hfk.symm ▸ hk⟩⟩))
        rw [← hdec_v]; exact congrArg (Classical.choose (hdecCell h sp ⟨0, by omega⟩)) (Fin.ext (by simpa only [Fin.val_cast] using hpos_val))
    refine ⟨?_, ?_⟩
    · rintro v u k hk rfl hu
      have hvi : p6a_vertAt hostOf locIdx (hostOf v) (locIdx v) = some v := p6a_vertAt_eq hostOf locIdx hloc_inj v
      have hui : p6a_vertAt hostOf locIdx (hostOf v) (locIdx u) = some u := by rw [← hu, p6a_vertAt_eq hostOf locIdx hloc_inj u]
      have h1 : k < p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) (locIdx v) (col (hostOf v)) (locIdx u) := by
        dsimp only [p6a_Q_loc, p6a_bwLoc]; simp only [hvi, p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf v) (Or.inl rfl), hui]; exact hk
      have h2 : k < p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) (locIdx u) (col (hostOf v)) (locIdx v) := by
        dsimp only [p6a_Q_loc, p6a_bwLoc]; simp only [hui, hu, p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf v) (Or.inl rfl), hvi, hbw_symm]; exact hk
      have hintra := hok.1 (locIdx v) (locIdx u) k h1 h2 (by simp [p6a_vPres, hvi]) (by simp [p6a_vPres, hui])
      have e1 := hvBit_eq_bV v u k hk rfl (Or.inl hu)
      have e2 := hvBit_eq_bV u v k (hbw_symm v u ▸ hk) hu (Or.inl rfl)
      dsimp only at e1 e2 ⊢
      rw [← e1, ← e2]
      have hcu : col (hostOf u) = col (hostOf v) := congrArg col hu
      let hvBit_loc (i : Fin (100 * D)) (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ)
          (hk' : k < p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) i c' j) : Bool :=
        let fV : Fin (numCols * (100 * D)) → ℕ := fun x =>
          let cj := (cjEquiv D numCols hD).symm x
          p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) i cj.1 cj.2
        let flatPos : Fin (∑ c'', ∑ j', p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) i c'' j') :=
          Fin.cast (sum_cj_eq hD (fun c'' j' => p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) i c'' j'))
            (flatEquiv fV ⟨cjEquiv D numCols hD (c', j), ⟨k, by dsimp only [fV]; rw [Equiv.symm_apply_apply]; exact hk'⟩⟩)
        if hi : p6a_vPres hostOf locIdx (hostOf v) i = true ∧ p6a_vAnc hostOf locIdx isAnchor (hostOf v) i = false then
          Classical.choose (hdecCell (hostOf v) sp ⟨1 + i.1, by omega⟩) (Fin.cast (by
            unfold part6a_locQ; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
            have hsub : (⟨1 + i.1 - 1, by omega⟩ : Fin (100 * D)) = i := Fin.ext (by dsimp; omega)
            rw [hsub, if_pos hi]) flatPos)
        else if hanc : ∃ i0 : Fin (100 * D), p6a_vPres hostOf locIdx (hostOf v) i0 = true ∧ p6a_vAnc hostOf locIdx isAnchor (hostOf v) i0 = true then
          if heq : i = Classical.choose hanc then
            Classical.choose (hdecCell (hostOf v) sp ⟨0, by omega⟩) (Fin.cast (by
              unfold part6a_locQ; dsimp only; rw [dif_pos rfl, dif_pos hanc, heq]) flatPos)
          else false
        else false
      have hleft : ∀ (q₁ q₂ : Fin numCols) (hq : q₁ = q₂)
          (hk1 : k < p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) (locIdx v) q₁ (locIdx u))
          (hk2 : k < p6a_Q_loc R adj col hostOf locIdx inBundleW (hostOf v) (locIdx v) q₂ (locIdx u)),
          hvBit_loc (locIdx v) q₁ (locIdx u) k hk1 = hvBit_loc (locIdx v) q₂ (locIdx u) k hk2 := by
        rintro q₁ _ rfl hk1 hk2; rfl
      exact (hleft (col (hostOf u)) (col (hostOf v)) hcu (hcu.symm ▸ h1) h1).trans hintra
    · intro e r hside
      have hq := hq_agree.2.2.2 e r hside
      let bitsS : Fin (p6a_qSeam R adj hostOf inBundleW e) → Bool := fun pos =>
        Classical.choose (hdecCell h sp ⟨1 + 100 * D + r.1, by omega⟩) (Fin.cast hq.symm pos)
      have hcell_s := (hcell_agree.2.2.2 r).2 e hside
      have hbitsS_enc : encOfQ _ bitsS = I_seam e sp := by
        have hgen_inv : ∀ (q₁ q₂ : ℕ) (he : q₁ = q₂) (g : Fin q₁ → Bool)
            (x : StrictPart (hOfQ q₁)) (y : StrictPart (hOfQ q₂)),
            encOfQ q₁ g = x → x.1 = y.1 → encOfQ q₂ (fun p => g (Fin.cast he.symm p)) = y := by
          rintro q₁ _ rfl g x y hx hxy; exact Subtype.ext (by rw [← hxy, ← hx]; rfl)
        exact hgen_inv _ _ hq _ _ _ (Classical.choose_spec (hdecCell h sp _)) hcell_s
      refine ⟨bitsS, hbitsS_enc, ?_⟩
      intro v u k hk hvu_e hv
      have hu_eq : (e.1.1 = h ∧ hostOf u = e.1.2) ∨ (e.1.2 = h ∧ hostOf u = e.1.1) := by
        rcases hvu_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm.trans hv, h2⟩
        · exact Or.inr ⟨h1.symm.trans hv, h2⟩
      have hr_col : part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col (hostOf u)) := by
        rcases hside with ⟨h1, hr⟩ | ⟨h1, hr⟩
        · rcases hu_eq with ⟨_, hu2⟩ | ⟨h2, _⟩
          · rw [hu2]; exact hr
          · exfalso; have := e.2.1; rw [h1, ← h2] at this; exact lt_irrefl _ this
        · rcases hu_eq with ⟨h2, _⟩ | ⟨_, hu2⟩
          · exfalso; have := e.2.1; rw [h2, ← h1] at this; exact lt_irrefl _ this
          · rw [hu2]; exact hr
      have hadj_u : adj h (hostOf u) = true := by
        rcases hu_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, h2]; exact e.2.2
        · rw [← h1, h2]; exact hadj_symm _ _ ▸ e.2.2
      have hvi : p6a_vertAt hostOf locIdx h (locIdx v) = some v := by rw [← hv, p6a_vertAt_eq hostOf locIdx hloc_inj v]
      have hQlt : k < p6a_Q_loc R adj col hostOf locIdx inBundleW h (locIdx v) (col (hostOf u)) (locIdx u) := by
        dsimp only [p6a_Q_loc, p6a_bwLoc]
        simp only [hvi, hv, p6a_nbrOf_eq adj hadj_symm col hcol h (hostOf u) (Or.inr hadj_u), p6a_vertAt_eq hostOf locIdx hloc_inj u]; exact hk
      have hseam_eq := hok.2 r (col (hostOf u)) hr_col (locIdx v) (locIdx u) (by simp [p6a_vPres, hvi]) k hQlt
      have e1 := hvBit_eq_bV v u k hk hv (Or.inr hadj_u)
      dsimp only at e1 ⊢
      rw [← e1, hseam_eq]
      dsimp only [bitsS]
      refine congrArg (Classical.choose (hdecCell h sp ⟨1 + 100 * D + r.1, by omega⟩)) (Fin.ext ?_)
      simp only [Fin.val_cast]
      change prefSum (seamOrderedW D numCols hD (col h) (col (hostOf u)) (p6a_vPres hostOf locIdx h) (p6a_Q_loc R adj col hostOf locIdx inBundleW h)) _ + k =
        prefSum (seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1) (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)) _ + k
      have hother : (e.1.1 = h ∧ e.1.2 = hostOf u) ∨ (e.1.1 = hostOf u ∧ e.1.2 = h) := by
        rcases hu_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1⟩
      have hsw := p6a_seam_symm hD R adj hadj_symm col hcol hostOf locIdx inBundleW hbw_symm e h (hostOf u) hother
      have hab_eq : (if (col h).1 < (col (hostOf u)).1 then locPairEquiv D hD (locIdx v, locIdx u)
          else locPairEquiv D hD (locIdx u, locIdx v)) =
          (if (col (hostOf v)).1 < (col (hostOf u)).1 then locPairEquiv D hD (locIdx v, locIdx u)
          else locPairEquiv D hD (locIdx u, locIdx v)) := by rw [hv]
      congr 1; exact congrArg₂ prefSum hsw hab_eq
  have hfind_r : ∀ h h' : Fin numHost, adj h h' = true →
      ∃ r : Fin g, part6a_locNbrCol g numCols (col h) (p6a_nbrPres adj col h) r = some (col h') := by
    intro h h' hadj
    have hcard : (Finset.univ.filter fun c' : Fin numCols => c' ≠ col h ∧ p6a_nbrPres adj col h c' = true).card ≤ g := by
      let N := Finset.univ.filter fun u : Fin numHost => adj h u = true
      have hsub : (Finset.univ.filter fun c' : Fin numCols => c' ≠ col h ∧ p6a_nbrPres adj col h c' = true) ⊆ N.image col := by
        intro c' hc'; have hsp := (Finset.mem_filter.mp hc').2
        cases hnb : p6a_nbrOf adj col h c' with
        | none => simp [p6a_nbrPres, hnb] at hsp
        | some u =>
          have hu := p6a_nbrOf_some adj col h c' u hnb
          have hadj_u : adj h u = true := by rcases hu.1 with rfl | h1; exact (hsp.1 hu.2.symm).elim; exact h1
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_u⟩, hu.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hadj_deg h))
    have hne_c : col h' ≠ col h :=
      hcol h' h (fun heq => by subst heq; rw [hadj_irrefl] at hadj; cases hadj) (Or.inl (hadj_symm _ _ ▸ hadj))
    have hpres_c : p6a_nbrPres adj col h (col h') = true := by
      simp [p6a_nbrPres, p6a_nbrOf_eq adj hadj_symm col hcol h h' (Or.inr hadj)]
    exact (part6a_local_props D g numCols hD hg (col h) (p6a_nbrPres adj col h)
      (p6a_vPres hostOf locIdx h) (p6a_vAnc hostOf locIdx isAnchor h)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW h)).2.2.1 hcard (col h') hne_c hpres_c
  have hbV_symm : ∀ (v u : Fin numVerts) (sp : Fin R) (k : ℕ) (hk : k < inBundleW v u / R),
      let idx1 := cjEquiv D numCols hD (col (hostOf u), locIdx u)
      let idx2 := cjEquiv D numCols hD (col (hostOf v), locIdx v)
      have hpos_bw : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at hk; omega
      have h1 : fBulkV v idx1 = inBundleW v u / R := by
        have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
          rcases hbw_adj v u hpos_bw with hh | hh; exact Or.inl hh.symm; exact Or.inr hh
        dsimp only [fBulkV, idx1, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
        simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
      have h2 : fBulkV u idx2 = inBundleW u v / R := by
        have hadj_v : hostOf v = hostOf u ∨ adj (hostOf u) (hostOf v) = true := by
          rcases hbw_adj v u hpos_bw with hh | hh; exact Or.inl hh; exact Or.inr (hadj_symm _ _ ▸ hh)
        dsimp only [fBulkV, idx2, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
        simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf u) (hostOf v) hadj_v, p6a_vertAt_eq hostOf locIdx hloc_inj v]
      bV v sp (Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v) ⟨idx1, ⟨k, h1.symm ▸ hk⟩⟩)) =
      bV u sp (Fin.cast (hBulkVSum u) (flatEquiv (fBulkV u) ⟨idx2, ⟨k, h2.symm ▸ (hbw_symm v u ▸ hk)⟩⟩)) := by
    intro v u sp k hk idx1 idx2 hpos_bw h1 h2
    by_cases hh : hostOf v = hostOf u
    · exact (hcell_ok (hostOf v) sp).1 v u k hk rfl hh.symm
    · have hadj_vu : adj (hostOf v) (hostOf u) = true := by
        rcases hbw_adj v u hpos_bw with h | h; exact (hh h).elim; exact h
      obtain ⟨r₁, hr₁⟩ := hfind_r (hostOf v) (hostOf u) hadj_vu
      obtain ⟨r₂, hr₂⟩ := hfind_r (hostOf u) (hostOf v) (hadj_symm _ _ ▸ hadj_vu)
      have hcol_ne : (col (hostOf v)).1 ≠ (col (hostOf u)).1 :=
        Fin.val_ne_of_ne (hcol (hostOf v) (hostOf u) hh (Or.inl hadj_vu))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hh) with hlt_h | hgt_h
      · let e : p6a_SeamIdx adj := ⟨(hostOf v, hostOf u), hlt_h, hadj_vu⟩
        obtain ⟨bs1, hbs1, heq1⟩ := (hcell_ok (hostOf v) sp).2 e r₁ (Or.inl ⟨rfl, hr₁⟩)
        obtain ⟨bs2, hbs2, heq2⟩ := (hcell_ok (hostOf u) sp).2 e r₂ (Or.inr ⟨rfl, hr₂⟩)
        have hbs_eq : bs1 = bs2 := (encOfQ _).injective (hbs1.trans hbs2.symm)
        rw [heq1 v u k hk (Or.inl ⟨rfl, rfl⟩) rfl, heq2 u v k (hbw_symm v u ▸ hk) (Or.inr ⟨rfl, rfl⟩) rfl, hbs_eq]
        congr 1; apply Fin.ext; simp only [Fin.val_cast]
        change prefSum _ (if (col (hostOf v)).1 < (col (hostOf u)).1 then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v)) + k =
          prefSum _ (if (col (hostOf u)).1 < (col (hostOf v)).1 then locPairEquiv D hD (locIdx u, locIdx v) else locPairEquiv D hD (locIdx v, locIdx u)) + k
        by_cases hlt_c : (col (hostOf v)).1 < (col (hostOf u)).1
        · rw [if_pos hlt_c, if_neg (by omega)]
        · rw [if_neg hlt_c, if_pos (by omega)]
      · let e : p6a_SeamIdx adj := ⟨(hostOf u, hostOf v), hgt_h, hadj_symm _ _ ▸ hadj_vu⟩
        obtain ⟨bs1, hbs1, heq1⟩ := (hcell_ok (hostOf v) sp).2 e r₁ (Or.inr ⟨rfl, hr₁⟩)
        obtain ⟨bs2, hbs2, heq2⟩ := (hcell_ok (hostOf u) sp).2 e r₂ (Or.inl ⟨rfl, hr₂⟩)
        have hbs_eq : bs1 = bs2 := (encOfQ _).injective (hbs1.trans hbs2.symm)
        rw [heq1 v u k hk (Or.inr ⟨rfl, rfl⟩) rfl, heq2 u v k (hbw_symm v u ▸ hk) (Or.inl ⟨rfl, rfl⟩) rfl, hbs_eq]
        congr 1; apply Fin.ext; simp only [Fin.val_cast]
        change prefSum _ (if (col (hostOf v)).1 < (col (hostOf u)).1 then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v)) + k =
          prefSum _ (if (col (hostOf u)).1 < (col (hostOf v)).1 then locPairEquiv D hD (locIdx u, locIdx v) else locPairEquiv D hD (locIdx v, locIdx u)) + k
        by_cases hlt_c : (col (hostOf v)).1 < (col (hostOf u)).1
        · rw [if_pos hlt_c, if_neg (by omega)]
        · rw [if_neg hlt_c, if_pos (by omega)]
  refine ⟨assignBulk, ?_, ?_⟩
  · funext e sp
    obtain ⟨r, hr⟩ := hfind_r e.1.1 e.1.2 e.2.2
    obtain ⟨bs, hbs, hagree⟩ := (hcell_ok e.1.1 sp).2 e r (Or.inl ⟨rfl, hr⟩)
    rw [← hbs]; congr 1; funext pos
    dsimp only [p6a_bitsOfBulkSeam]
    let fS_e := seamOrderedW D numCols hD (col e.1.1) (col e.1.2) (p6a_vPres hostOf locIdx e.1.1)
      (p6a_Q_loc R adj col hostOf locIdx inBundleW e.1.1)
    have hS_e : (∑ x, fS_e x) = p6a_qSeam R adj hostOf inBundleW e := by
      rw [sum_seamOrderedW, p6a_seam_sum R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj e.1.1 e.1.2 e.2.2]
    let abk := (flatEquiv fS_e).symm (Fin.cast hS_e.symm pos)
    let p := (locPairEquiv D hD).symm abk.1
    let i1 := if (col e.1.1).1 < (col e.1.2).1 then p.1 else p.2
    let i2 := if (col e.1.1).1 < (col e.1.2).1 then p.2 else p.1
    have hpos : 0 < fS_e abk.1 := Nat.pos_of_ne_zero fun h0 => by have := abk.2.2; omega
    have hnb := p6a_nbrOf_eq adj hadj_symm col hcol e.1.1 e.1.2 (Or.inr e.2.2)
    split
    · rename_i h1
      change p6a_vertAt hostOf locIdx e.1.1 i1 = none at h1
      exfalso; dsimp only [fS_e, seamOrderedW, i1, p] at hpos h1
      by_cases hlt : (col e.1.1).1 < (col e.1.2).1
      · simp only [if_pos hlt] at hpos h1; simp [p6a_vPres, h1] at hpos
      · simp only [if_neg hlt] at hpos h1; simp [p6a_vPres, h1] at hpos
    · rename_i v h1
      change p6a_vertAt hostOf locIdx e.1.1 i1 = some v at h1
      split
      · rename_i h2
        change p6a_vertAt hostOf locIdx e.1.2 i2 = none at h2
        exfalso; have hv := p6a_vertAt_some hostOf locIdx e.1.1 i1 v h1
        dsimp only [fS_e, seamOrderedW, i1, i2, p] at hpos h1 h2
        by_cases hlt : (col e.1.1).1 < (col e.1.2).1
        · simp only [if_pos hlt] at hpos h1 h2; simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2, Nat.zero_div] at hpos
        · simp only [if_neg hlt] at hpos h1 h2; simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2, Nat.zero_div] at hpos
      · rename_i u h2
        change p6a_vertAt hostOf locIdx e.1.2 i2 = some u at h2
        have hv := p6a_vertAt_some hostOf locIdx e.1.1 i1 v h1
        have hu := p6a_vertAt_some hostOf locIdx e.1.2 i2 u h2
        have hlt_q : abk.2.1 < inBundleW v u / R := by
          let n := abk.2.1; have h1' : n < fS_e abk.1 := abk.2.2
          have hfS_eq : fS_e abk.1 = inBundleW v u / R := by
            dsimp only [fS_e, seamOrderedW]
            by_cases hlt : (col e.1.1).1 < (col e.1.2).1
            · rw [if_pos hlt]; simp only [i1, i2, p, if_pos hlt] at h1 h2
              simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2]
            · rw [if_neg hlt]; simp only [i1, i2, p, if_neg hlt] at h1 h2
              simp [p6a_vPres, p6a_Q_loc, p6a_bwLoc, h1, hv.1, hnb, h2]
          rw [hfS_eq] at h1'; exact h1'
        have hag := hagree v u abk.2.1 hlt_q (Or.inl ⟨hv.1, hu.1⟩) hv.1
        have hab : (if (col (hostOf v)).1 < (col (hostOf u)).1
            then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v)) = abk.1 := by
          rw [hv.1, hu.1, hv.2, hu.2]
          by_cases hlt : (col e.1.1).1 < (col e.1.2).1
          · simp only [if_pos hlt, i1, i2]; exact (locPairEquiv D hD).apply_symm_apply abk.1
          · simp only [if_neg hlt, i1, i2]; exact (locPairEquiv D hD).apply_symm_apply abk.1
        have hpos_eq : Fin.cast hS_e (flatEquiv fS_e ⟨if (col (hostOf v)).1 < (col (hostOf u)).1
            then locPairEquiv D hD (locIdx v, locIdx u) else locPairEquiv D hD (locIdx u, locIdx v),
            ⟨abk.2.1, hab.symm ▸ abk.2.2⟩⟩) = pos := by
          apply Fin.ext
          simp only [Fin.val_cast]
          have harg : ∀ (x : Fin ((100 * D) * (100 * D))) (hx : x = abk.1),
              (⟨x, ⟨abk.2.1, hx.symm ▸ abk.2.2⟩⟩ : Σ y, Fin (fS_e y)) = abk := by
            rintro x rfl; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
          rw [harg _ hab]
          exact congrArg Fin.val ((flatEquiv fS_e).apply_symm_apply (Fin.cast hS_e.symm pos))
        rw [(congrArg bs hpos_eq.symm).trans hag.symm]
        by_cases hvu : v.1 < u.1
        · rw [dif_pos hvu]
        · rw [dif_neg hvu]; exact hbV_symm v u sp abk.2.1 hlt_q
  · funext v sp
    rw [← hbV_eq v sp]; congr 1; funext pos
    dsimp only [p6a_bitsOfBulkV]
    let kj := (flatEquiv (fBulkV v)).symm (Fin.cast (hBulkVSum v).symm pos)
    let cj := (cjEquiv D numCols hD).symm kj.1
    have hpos : 0 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R :=
      Nat.pos_of_ne_zero fun h0 => by
        have hkj : kj.2.1 < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R := kj.2.2; omega
    split
    · rename_i h1
      change p6a_nbrOf adj col (hostOf v) cj.1 = none at h1
      exfalso; dsimp only [p6a_bwLoc] at hpos; simp only [h1] at hpos; simp [Nat.zero_div] at hpos
    · rename_i h' h1
      change p6a_nbrOf adj col (hostOf v) cj.1 = some h' at h1
      split
      · rename_i h2
        change p6a_vertAt hostOf locIdx h' cj.2 = none at h2
        exfalso; dsimp only [p6a_bwLoc] at hpos; simp only [h1, h2] at hpos; simp [Nat.zero_div] at hpos
      · rename_i u h2
        change p6a_vertAt hostOf locIdx h' cj.2 = some u at h2
        have hh' := p6a_nbrOf_some adj col (hostOf v) cj.1 h' h1
        have hu := p6a_vertAt_some hostOf locIdx h' cj.2 u h2
        have hlt : kj.2.1 < inBundleW v u / R := by
          let n := kj.2.1; have hkj : n < p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R := kj.2.2
          have hbw : p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 = inBundleW v u := by
            dsimp only [p6a_bwLoc]; simp only [h1, h2]
          rw [hbw] at hkj; exact hkj
        have hkj1 : kj.1 = cjEquiv D numCols hD (col (hostOf u), locIdx u) := by
          rw [← (cjEquiv D numCols hD).apply_symm_apply kj.1]
          congr 1; exact Prod.ext (by change cj.1 = col (hostOf u); rw [hu.1, hh'.2]) hu.2.symm
        have hpos_eq : Fin.cast (hBulkVSum v) (flatEquiv (fBulkV v)
            ⟨cjEquiv D numCols hD (col (hostOf u), locIdx u), ⟨kj.2.1, hkj1 ▸ kj.2.2⟩⟩) = pos := by
          apply Fin.ext; simp only [Fin.val_cast]
          have harg : ∀ (x : Fin (numCols * (100 * D))) (hx : kj.1 = x),
              (⟨x, ⟨kj.2.1, hx ▸ kj.2.2⟩⟩ : Σ y, Fin (fBulkV v y)) = kj := by
            rintro x rfl; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
          rw [harg _ hkj1]
          exact congrArg Fin.val ((flatEquiv (fBulkV v)).apply_symm_apply (Fin.cast (hBulkVSum v).symm pos))
        by_cases hvu : v.1 < u.1
        · rw [dif_pos hvu]; dsimp only [assignBulk]; rw [hpos_eq]
        · rw [dif_neg hvu]; dsimp only [assignBulk]; rw [← hbV_symm v u sp kj.2.1 hlt, hpos_eq]

private lemma part6a_global_factorization (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (R numHost nExt : ℕ) (hR : 1 ≤ R)
    (adj : Fin numHost → Fin numHost → Bool)
    (hadj_symm : ∀ u v, adj u v = adj v u) (hadj_irrefl : ∀ u, adj u u = false)
    (hadj_deg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (numVerts numIntEdges : ℕ) (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hIntPos : ∀ e : Fin numIntEdges,
      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card)
    (hExt : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool) (extDeg : Fin numVerts → ℕ)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (_hext_anc : ∀ v p b, wire v p = Sum.inr b → isAnchor v = true)
    (hanc_uniq : ∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w)
    (_hno_ext : ∀ v, isAnchor v = false → extDeg v = 0)
    (hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (hbw_irrefl : ∀ u, inBundleW u u = 0)
    (hbw_adj : ∀ u v, 0 < inBundleW u v →
      hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (hdeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (hext_iff : ∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b)
    (hcanon : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW u v') + j ∧
        wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e)
    (_hwire_adj : ∀ v₁ p₁ v₂ p₂ e,
      wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
      hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) :
    let s_cell : ℕ := 1 + 100 * D + g
    let locQ := part6a_locQ D g numCols
    let locNbrCol := part6a_locNbrCol g numCols
    let locForm := part6a_locForm D g numCols hD hOfQ encOfQ
    let locVertBulk := part6a_locVertBulk D numCols hD hOfQ encOfQ
    let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
        (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
    let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
      @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
        (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
    let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
    let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
    let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
      match vertAt h i with | none => false | some v => isAnchor v
    let bwLoc (v : Fin numVerts) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match nbrOf (hostOf v) c with
      | some h' => match vertAt h' j with | some u => inBundleW v u | none => 0
      | none => 0
    let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match vertAt h i with | some v => bwLoc v c j / R | none => 0
    let qV (v : Fin numVerts) : ℕ := ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j / R
    let remV (v : Fin numVerts) : ℕ := ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j % R
    let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
    let qSeam (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u / R
    let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
      Fin (inBundleW p.1.1 p.1.2 % R)
    ∃ (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
      (vRemEdge : ∀ v : Fin numVerts, Fin (remV v) → RemIdx)
      (cellTuple :
        (∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e))) →
        (∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v))) →
        ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin s_cell),
          StrictPart (hOfQ (locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s))),
      (∀ h : Fin numHost,
        (∀ v : Fin numVerts, hostOf v = h → isAnchor v = true →
          locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = qV v) ∧
        ((∀ v : Fin numVerts, hostOf v = h → isAnchor v = false) →
          locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = 0) ∧
        (∀ v : Fin numVerts, hostOf v = h → isAnchor v = false →
          locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + (locIdx v).1, by omega⟩ = qV v) ∧
        (∀ e : SeamIdx, ∀ r : Fin g,
          ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
           (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
          locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + 100 * D + r.1, by omega⟩ = qSeam e)) ∧
      (∀ I_seam I_vert h sp,
        (∀ v, hostOf v = h → isAnchor v = true →
          (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (I_vert v sp).1) ∧
        ((∀ v, hostOf v = h → isAnchor v = false) →
          (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
        (∀ i : Fin (100 * D),
          (∀ v, hostOf v = h → locIdx v = i → isAnchor v = false →
            (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (I_vert v sp).1) ∧
          ((∀ v, hostOf v = h → locIdx v = i → isAnchor v = true) →
            (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1)) ∧
        (∀ r : Fin g,
          (locNbrCol (col h) (nbrPres h) r = none →
            (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
          (∀ e : SeamIdx,
            ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
             (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
            (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (I_seam e sp).1))) ∧
      (∀ v (p : Fin (deg v)) (hp : p.1 < extDeg v),
        wire v p = Sum.inr (vExtBit v ⟨p.1, hp⟩)) ∧
      (∀ v (q : Fin (remV v)), (vRemEdge v q).1.1.1 = v ∨ (vRemEdge v q).1.1.2 = v) ∧
      (∀ v : Fin numVerts, qV v = ∑ u : Fin numVerts, inBundleW v u / R) ∧
      (∀ v : Fin numVerts, remV v = ∑ u : Fin numVerts, inBundleW v u % R) ∧
      (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
        let 𝒩 : TensorNet K nExt :=
          { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
            wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
            table := tables }
        𝒩.eval x =
          ∑ assignRem : RemIdx → Bool,
            ∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e)),
              ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v)),
                (∏ v : Fin numVerts,
                  locVertBulk K R (deg v) (extDeg v) (bwLoc v) (tables v)
                    (fun p => x (vExtBit v p))
                    (fun q => assignRem (vRemEdge v q))
                    (I_vert v)) *
                (∏ h : Fin numHost,
                  ∏ sp : Fin R,
                    locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
                      (cellTuple I_seam I_vert h sp))) := by
  intro s_cell locQ locNbrCol locForm locVertBulk nbrOf vertAt nbrPres vPres vAnc bwLoc Q_loc qV remV SeamIdx qSeam RemIdx
  let vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt := fun v p =>
    (hext_iff v ⟨p.1, by have := hdeg v; omega⟩).mp p.2 |>.choose
  have hvExt_spec : ∀ v (p : Fin (deg v)) (hp : p.1 < extDeg v),
      wire v p = Sum.inr (vExtBit v ⟨p.1, hp⟩) := fun v p hp =>
    ((hext_iff v ⟨p.1, by have := hdeg v; omega⟩).mp hp).choose_spec
  let vRemEdge := p6a_vRemEdge hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl
  have hvRem_inc : ∀ v (q : Fin (remV v)), (vRemEdge v q).1.1.1 = v ∨ (vRemEdge v q).1.1.2 = v := fun v q => by
    dsimp only [vRemEdge, p6a_vRemEdge]
    split <;> try contradiction
    split <;> try contradiction
    split_ifs <;> simp
  let cellTuple := p6a_cellTuple hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm
  refine ⟨vExtBit, vRemEdge, cellTuple,
    fun h => p6a_hq_agree hD hg R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm h,
    fun I_seam I_vert h sp => p6a_hcell_agree hD hg hOfQ encOfQ R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW hloc_inj hanc_uniq hbw_symm I_seam I_vert h sp,
    hvExt_spec, hvRem_inc,
    fun v => sum_bwLoc_eq adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj v (· / R) (Nat.zero_div R),
    fun v => sum_bwLoc_eq adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj v (· % R) (Nat.zero_mod R),
    ?_⟩
  intro tables x 𝒩
  obtain ⟨eEquiv, heEquiv⟩ := part6a_edge_equiv hD adj hadj_symm col hcol deg wire hInt hIntPos
    hostOf locIdx extDeg inBundleW hloc_inj hbw_symm hbw_irrefl hbw_adj hdeg hext_iff hcanon
  let eSplit : (Σ p : p6a_PairIdx numVerts, Fin (inBundleW p.1.1 p.1.2)) ≃
      (Fin R × p6a_BulkSlot R inBundleW) ⊕ p6a_RemIdx R inBundleW :=
    { toFun := fun ⟨p, j⟩ =>
        if hlt : j.1 < (inBundleW p.1.1 p.1.2 / R) * R then
          Sum.inl (⟨j.1 % R, Nat.mod_lt _ (by omega)⟩, ⟨p, ⟨j.1 / R, (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩⟩)
        else
          Sum.inr ⟨p, ⟨j.1 - (inBundleW p.1.1 p.1.2 / R) * R, by
            have h1 := j.2; have h2 := Nat.div_add_mod (inBundleW p.1.1 p.1.2) R; rw [Nat.mul_comm R] at h2; omega⟩⟩
      invFun := fun s => match s with
        | Sum.inl (sp, ⟨p, qj⟩) => ⟨p, ⟨qj.1 * R + sp.1, by
            have h1 := Nat.div_add_mod (inBundleW p.1.1 p.1.2) R
            calc qj.1 * R + sp.1 < qj.1 * R + R := Nat.add_lt_add_left sp.2 _
              _ = (qj.1 + 1) * R := by ring
              _ ≤ (inBundleW p.1.1 p.1.2 / R) * R := Nat.mul_le_mul_right _ qj.2
              _ ≤ inBundleW p.1.1 p.1.2 := by rw [Nat.mul_comm]; omega⟩⟩
        | Sum.inr ⟨p, rj⟩ => ⟨p, ⟨(inBundleW p.1.1 p.1.2 / R) * R + rj.1, by
            have h1 := rj.2; have h2 := Nat.div_add_mod (inBundleW p.1.1 p.1.2) R; rw [Nat.mul_comm R] at h2; omega⟩⟩
      left_inv := fun ⟨p, j⟩ => by
        dsimp only; split_ifs with hlt
        · refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_)); dsimp only; rw [Nat.mul_comm (j.1 / R) R, Nat.div_add_mod]
        · refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      right_inv := fun s => by
        cases s with
        | inl y =>
          rcases y with ⟨sp, ⟨p, qj⟩⟩; dsimp only
          have hlt : qj.1 * R + sp.1 < (inBundleW p.1.1 p.1.2 / R) * R := by
            calc qj.1 * R + sp.1 < qj.1 * R + R := Nat.add_lt_add_left sp.2 _
              _ = (qj.1 + 1) * R := by ring
              _ ≤ (inBundleW p.1.1 p.1.2 / R) * R := Nat.mul_le_mul_right _ qj.2
          rw [dif_pos hlt]; congr 1
          refine Prod.ext (Fin.ext ?_) (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
          · dsimp only; rw [Nat.mul_comm qj.1 R, Nat.mul_add_mod, Nat.mod_eq_of_lt sp.2]
          · dsimp only; rw [Nat.mul_comm qj.1 R, Nat.mul_add_div (by omega), Nat.div_eq_of_lt sp.2, add_zero]
        | inr y =>
          rcases y with ⟨p, rj⟩; dsimp only
          have hnot : ¬ (inBundleW p.1.1 p.1.2 / R) * R + rj.1 < (inBundleW p.1.1 p.1.2 / R) * R := by omega
          rw [dif_neg hnot]; congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))) }
  let eAssign : (Fin numIntEdges → Bool) ≃ (RemIdx → Bool) × (Fin R → p6a_BulkSlot R inBundleW → Bool) :=
    (Equiv.arrowCongr (eEquiv.trans eSplit) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))))
  dsimp only [TensorNet.eval, 𝒩]
  rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun assignRem _ => ?_
  let mkPair (assignBulk : Fin R → p6a_BulkSlot R inBundleW → Bool) :
      (∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e))) ×
      (∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v))) :=
    (fun e sp => encOfQ _ (p6a_bitsOfBulkSeam hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl assignBulk e sp),
     fun v sp => encOfQ _ (p6a_bitsOfBulkV hD R adj col hostOf locIdx inBundleW hbw_symm hbw_irrefl assignBulk v sp))
  have hmk_inj : Function.Injective mkPair := by
    intro ab₁ ab₂ heq; funext sp ⟨⟨⟨v, u⟩, hvu⟩, k⟩
    have hv_eq := congrFun (congrFun (congrArg Prod.snd heq) v) sp
    have hbits_eq := (encOfQ _).injective hv_eq
    let idx := cjEquiv D numCols hD (col (hostOf u), locIdx u)
    have hpos_bw : 0 < inBundleW v u := Nat.pos_of_ne_zero fun h0 => by
      let k1 := k.1; have hk2 : k1 < inBundleW v u / R := k.2; rw [h0, Nat.zero_div] at hk2; omega
    have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hpos_bw with h | h; exact Or.inl h.symm; exact Or.inr h
    let fBV : Fin (numCols * (100 * D)) → ℕ := fun x =>
      let cj := (cjEquiv D numCols hD).symm x; p6a_bwLoc adj col hostOf locIdx inBundleW v cj.1 cj.2 / R
    have hfk : fBV idx = inBundleW v u / R := by
      dsimp only [fBV, idx, p6a_bwLoc]; rw [Equiv.symm_apply_apply]; dsimp only
      simp only [p6a_nbrOf_eq adj hadj_symm col hcol (hostOf v) (hostOf u) hadj_u, p6a_vertAt_eq hostOf locIdx hloc_inj u]
    have hval := congrFun hbits_eq (Fin.cast (sum_cj_eq hD fun c j => p6a_bwLoc adj col hostOf locIdx inBundleW v c j / R)
      (flatEquiv fBV ⟨idx, ⟨k.1, hfk.symm ▸ k.2⟩⟩))
    rw [p6a_bitsV_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl hbw_adj ab₁ v u sp k.1 k.2,
        p6a_bitsV_at hD R adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_symm hbw_irrefl hbw_adj ab₂ v u sp k.1 k.2,
        dif_pos hvu, dif_pos hvu] at hval
    exact hval
  rw [← Fintype.sum_prod_type (f := fun p : (∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e))) ×
      (∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v))) =>
    (∏ v : Fin numVerts, locVertBulk K R (deg v) (extDeg v) (bwLoc v) (tables v)
      (fun q => x (vExtBit v q)) (fun q => assignRem (vRemEdge v q)) (p.2 v)) *
    (∏ h : Fin numHost, ∏ sp : Fin R, locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
      (cellTuple p.1 p.2 h sp)))]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkPair))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj h)]
    refine Finset.sum_congr rfl fun assignBulk _ => ?_
    have hprod_one : (∏ h : Fin numHost, ∏ sp : Fin R,
        locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
          (cellTuple (mkPair assignBulk).1 (mkPair assignBulk).2 h sp)) = 1 :=
      Finset.prod_eq_one fun h _ => Finset.prod_eq_one fun sp _ =>
        p6a_on_image_locForm hD hg hOfQ encOfQ K R adj hadj_symm col hcol hostOf locIdx isAnchor inBundleW
          hloc_inj hanc_uniq hbw_symm hbw_irrefl hbw_adj assignBulk h sp
    rw [hprod_one, mul_one]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact p6a_on_image_vertBulk hD hOfQ encOfQ K R hR adj hadj_symm col hcol deg wire hostOf locIdx extDeg inBundleW
      hloc_inj hbw_symm hbw_irrefl hbw_adj hdeg vExtBit hvExt_spec eEquiv heEquiv assignRem assignBulk
      (eAssign.symm (assignRem, assignBulk))
      (fun e p j hlt he => by
        change Sum.elim (Function.uncurry assignBulk) assignRem (eSplit (eEquiv e)) = _
        rw [he]; dsimp only [eSplit, Equiv.coe_fn_mk]; rw [dif_pos hlt]; rfl)
      (fun e p j hge he => by
        change Sum.elim (Function.uncurry assignBulk) assignRem (eSplit (eEquiv e)) = _
        rw [he]; dsimp only [eSplit, Equiv.coe_fn_mk]; rw [dif_neg hge]; rfl)
      v (tables v) x
  · rintro ⟨I_seam, I_vert⟩ _ hnot
    by_contra hne0
    have hv_nz : ∀ v : Fin numVerts,
        locVertBulk K R (deg v) (extDeg v) (bwLoc v) (tables v)
          (fun p => x (vExtBit v p)) (fun q => assignRem (vRemEdge v q)) (I_vert v) ≠ 0 := by
      intro v hv0; apply hne0; rw [Finset.prod_eq_zero (Finset.mem_univ v) hv0, zero_mul]
    have hf_nz : ∀ h sp,
        locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) (cellTuple I_seam I_vert h sp) ≠ 0 := by
      intro h sp hf0; apply hne0; rw [Finset.prod_eq_zero (Finset.mem_univ h) (Finset.prod_eq_zero (Finset.mem_univ sp) hf0), mul_zero]
    obtain ⟨ab, h1, h2⟩ := p6a_off_image_vanish hD hg hOfQ encOfQ K R adj hadj_symm hadj_irrefl hadj_deg col hcol
      deg hostOf locIdx isAnchor extDeg inBundleW hloc_inj hanc_uniq hbw_symm hbw_irrefl hbw_adj
      vExtBit tables x assignRem I_seam I_vert hv_nz hf_nz
    exact hnot (Finset.mem_image.mpr ⟨ab, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩)

end Part6aFactor

/-! ### Section 3: Generic `Fintype` binary codec and Elias-gamma `(T, numCols)` header (`part6b`) -/

private def natToBits (L n : ℕ) : Fin L → Bool := fun i => Nat.testBit n i.1

private def bitsToNat {L : ℕ} (f : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if f i then 2 ^ i.1 else 0

private lemma bitsToNat_natToBits (L : ℕ) : ∀ n : ℕ, n < 2 ^ L → bitsToNat (natToBits L n) = n := by
  induction L with
  | zero =>
    intro n hn; dsimp only [bitsToNat]; simp only [Finset.univ_eq_empty, Finset.sum_empty]; omega
  | succ L ih =>
    intro n hn
    unfold bitsToNat; rw [Fin.sum_univ_succ]
    have h0 : (if natToBits (L + 1) n 0 then 2 ^ (0 : Fin (L + 1)).1 else 0) = n % 2 := by
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero, pow_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have hrest : (∑ i : Fin L, if natToBits (L + 1) n i.succ then 2 ^ i.succ.1 else 0) =
        2 * bitsToNat (natToBits L (n / 2)) := by
      unfold bitsToNat; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, pow_succ]
      by_cases htb : (n / 2).testBit i.1 = true
      · simp only [htb, ite_true]; ring
      · simp [htb]
    rw [h0, hrest, ih (n / 2) (by rw [pow_succ'] at hn; omega)]
    have := Nat.div_add_mod n 2; omega

private lemma natToBits_bitsToNat (L : ℕ) : ∀ f : Fin L → Bool, natToBits L (bitsToNat f) = f := by
  induction L with
  | zero => intro f; funext i; exact i.elim0
  | succ L ih =>
    intro f
    let f' : Fin L → Bool := fun j => f j.succ
    have hval : bitsToNat f = (if f 0 then 1 else 0) + 2 * bitsToNat f' := by
      unfold bitsToNat; rw [Fin.sum_univ_succ]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f', Fin.val_succ]; rw [pow_succ]; split_ifs <;> ring
    funext i
    refine Fin.cases ?_ ?_ i
    · dsimp only [natToBits]; rw [Fin.val_zero, hval, Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      dsimp only [natToBits, Fin.val_succ]; rw [hval, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat f') / 2 = bitsToNat f' := by
        cases f 0 <;> simp [Nat.add_mul_div_left]
      rw [hdiv]; exact congrFun (ih f') j

private def natToList (k n : ℕ) : List Bool := List.ofFn (natToBits k n)

private def listToNat (l : List Bool) : ℕ := bitsToNat (fun i : Fin l.length => l[i])

private lemma listToNat_natToList (k n : ℕ) (hn : n < 2 ^ k) : listToNat (natToList k n) = n := by
  have hlen : (natToList k n).length = k := List.length_ofFn
  have hconv : listToNat (natToList k n) = bitsToNat (natToBits k n) := by
    unfold listToNat bitsToNat
    refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (fun _ => by simp) fun i _ => ?_
    have hi : (natToList k n)[i] = natToBits k n (Fin.cast hlen i) := by
      dsimp only [natToList]; exact List.getElem_ofFn (f := natToBits k n) (i := i.1) (h := i.2)
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, hi]
  rw [hconv, bitsToNat_natToBits k n hn]

private def takeLeadingTrues : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: xs => (takeLeadingTrues xs).map fun p => (p.1 + 1, p.2)
  | false :: xs => some (0, xs)

private lemma takeLeadingTrues_spec (k : ℕ) (rest : List Bool) :
    takeLeadingTrues (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, takeLeadingTrues, ih]

private lemma part6b_codecs :
    (∀ {α : Type} [Fintype α] {L : ℕ}, Fintype.card α ≤ 2 ^ L →
      ∃ (enc : α → (Fin L → Bool)) (dec : (Fin L → Bool) → Option α),
        (∀ a, dec (enc a) = some a) ∧
        (∀ bits a, dec bits = some a → bits = enc a)) ∧
    (∀ (C_D : ℕ), 1 ≤ C_D →
      ∃ (packHdr : ℕ → ℕ → List Bool → List Bool)
        (unpackHdr : List Bool → Option (ℕ × ℕ × List Bool)),
        (∀ T numCols payload, numCols ≤ C_D →
          unpackHdr (packHdr T numCols payload) = some (T, numCols, payload)) ∧
        (∀ T numCols payload, numCols ≤ C_D →
          (packHdr T numCols payload).length ≤
            2 * (Nat.log 2 T + 1) + (Nat.log 2 C_D + 1) + payload.length + 2)) := by
  refine ⟨?_, ?_⟩
  · intro α _ L hcard
    let e := Fintype.equivFin α
    refine ⟨fun a => natToBits L (e a).1,
      fun bits => if h : bitsToNat bits < Fintype.card α then some (e.symm ⟨bitsToNat bits, h⟩) else none,
      ?_, ?_⟩
    · intro a
      dsimp only
      have hlt : (e a).1 < 2 ^ L := lt_of_lt_of_le (e a).2 hcard
      rw [bitsToNat_natToBits L (e a).1 hlt, dif_pos (e a).2]; simp
    · intro bits a hdec
      dsimp only at hdec
      by_cases hlt : bitsToNat bits < Fintype.card α
      · rw [dif_pos hlt] at hdec; cases hdec
        have heq : (e (e.symm ⟨bitsToNat bits, hlt⟩)).1 = bitsToNat bits := by simp
        dsimp only; rw [heq, natToBits_bitsToNat L bits]
      · rw [dif_neg hlt] at hdec; cases hdec
  · intro C_D _hCD
    let wC : ℕ := Nat.log 2 C_D + 1
    let packHdr : ℕ → ℕ → List Bool → List Bool := fun T numCols payload =>
      let k := Nat.log 2 T + 1
      List.replicate k true ++ [false] ++ natToList k T ++ natToList wC numCols ++ payload
    let unpackHdr : List Bool → Option (ℕ × ℕ × List Bool) := fun l =>
      match takeLeadingTrues l with
      | none => none
      | some (k, rest) =>
        if k + wC ≤ rest.length then
          some (listToNat (rest.take k), listToNat ((rest.drop k).take wC), rest.drop (k + wC))
        else none
    refine ⟨packHdr, unpackHdr, ?_, ?_⟩
    · intro T numCols payload hnc
      dsimp only [packHdr, unpackHdr]
      let k := Nat.log 2 T + 1
      have hT_lt : T < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) T
      have hC_lt : numCols < 2 ^ wC := lt_of_le_of_lt hnc (Nat.lt_pow_succ_log_self (by norm_num) C_D)
      have hassoc : List.replicate k true ++ [false] ++ natToList k T ++ natToList wC numCols ++ payload =
          List.replicate k true ++ false :: (natToList k T ++ natToList wC numCols ++ payload) := by
        simp [List.append_assoc]
      rw [hassoc, takeLeadingTrues_spec]
      dsimp only
      have hlenT : (natToList k T).length = k := List.length_ofFn
      have hlenC : (natToList wC numCols).length = wC := List.length_ofFn
      have hle : k + wC ≤ (natToList k T ++ natToList wC numCols ++ payload).length := by
        simp [hlenT, hlenC]
      rw [if_pos hle]
      have htake1 : (natToList k T ++ natToList wC numCols ++ payload).take k = natToList k T := by
        rw [List.append_assoc, List.take_left' hlenT]
      have hdrop1 : (natToList k T ++ natToList wC numCols ++ payload).drop k = natToList wC numCols ++ payload := by
        rw [List.append_assoc, List.drop_left' hlenT]
      have htake2 : (natToList wC numCols ++ payload).take wC = natToList wC numCols :=
        List.take_left' hlenC
      have hdrop2 : (natToList k T ++ natToList wC numCols ++ payload).drop (k + wC) = payload := by
        rw [← List.drop_drop, hdrop1, List.drop_left' hlenC]
      rw [htake1, hdrop1, htake2, hdrop2, listToNat_natToList k T hT_lt, listToNat_natToList wC numCols hC_lt]
    · intro T numCols payload _
      dsimp only [packHdr]
      have hlenT : (natToList (Nat.log 2 T + 1) T).length = Nat.log 2 T + 1 := List.length_ofFn
      have hlenC : (natToList wC numCols).length = wC := List.length_ofFn
      simp only [List.length_append, List.length_replicate, List.length_singleton, hlenT, hlenC, wC]
      omega

/-! ### Section 4: Pure Sphere-B seam-clearance loop (`part6c`) -/

private def twinParity {R' E : ℕ} (F : StrictPartPow (2 * R') E) : Prop :=
  ∀ r : Fin R',
    (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
    (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2

private noncomputable def clearB_wStep (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (act : Finset (Fin S)) (v o_c : Fin S)
    (hv : v ∈ act) (ho : o_c ∈ act) (hvo : v ≠ o_c) : Fin S → ℤ → K :=
  Classical.choose (local_conc_step5.1 p K 0 S ζ hζ act v o_c hv ho hvo ∅
    (Finset.empty_subset _) (Finset.notMem_empty _) (Finset.notMem_empty _) 1 le_rfl)

private lemma clearB_one_step (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (act : Finset (Fin S)) (v o_c : Fin S)
    (hv : v ∈ act) (ho : o_c ∈ act) (hvo : v ≠ o_c)
    (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
    (hsupp : ∀ u : Fin S, u ∉ act → E_B u = 0)
    (htwin : ∀ u : Fin S, twinParity (I_B u)) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let w := clearB_wStep p K S ζ hζ act v o_c hv ho hvo
    (∏ sp' : Fin (2 * R'),
      pfaffianList (cauchyPairEntry ζ)
        (cauchyVerts (m := fun x => ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
          (fun x => ⟨(I_B x).1 sp', rfl⟩))) =
    ∑ u ∈ act.erase v,
      let J : ℤ := if u = o_c then 0 else -1
      let B_cap : ℕ := Int.toNat (((E_B u : ℤ) + (E_B v : ℤ)) + 2 * J)
      ∑ E'_B : Fin (B_cap + 1),
        if (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * J ∧
           E'_B.1 % 2 = (E_B u + E_B v) % 2 then
          w u (((E'_B.1 : ℤ) - ((E_B u : ℤ) + (E_B v : ℤ))) / 2) *
          (∑ F_B : StrictPartPow (2 * R') E'_B.1,
            if twinParity F_B then
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                  (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                  (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                  ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun x => if x = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else if x = v then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                    (fun x => if hx : x = u then ⟨F_B.1 sp', by simp [hx]⟩
                      else if hv' : x = v then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                      else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
            else 0)
        else 0 := by
  intro twoPt w
  have hspec := Classical.choose_spec (local_conc_step5.1 p K 0 S ζ hζ act v o_c hv ho hvo ∅
    (Finset.empty_subset _) (Finset.notMem_empty _) (Finset.notMem_empty _) 1 le_rfl)
  have hstep := hspec 0 R' (fun _ => 0) E_B (fun _ => ⟨Fin.elim0, by simp⟩) I_B
    (fun u hu => ⟨rfl, hsupp u hu⟩) (fun _ r => r.elim0) (fun u r => htwin u r)
  simp only [pow_zero, Nat.mul_zero, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul, Finset.card_empty, Nat.cast_zero, Nat.cast_one,
    zero_mul, Finset.notMem_empty, ite_false, zero_add] at hstep
  rw [hstep]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- Split `∑ E'_A : Fin (B_cap + 1)` into `E'_A = 0` and `E'_A > 0` (which has empty `StrictPartPow 0 E'_A`!)
  rw [Fin.sum_univ_succ]
  have hBcap : Int.toNat (((p ^ 0 : ℕ) : ℤ) * ((0 : ℕ) + (0 : ℕ)) + (E_B u : ℤ) + (E_B v : ℤ) +
      2 * (if u = o_c then ((0 : ℕ) : ℤ) * ((1 : ℕ) - 1)
        else if u ∈ (∅ : Finset (Fin S)) then -(1 : ℕ) else -1)) =
      Int.toNat (((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) := by
    simp [pow_zero]
  have htail0 : ∀ (n : ℕ), 0 < n →
      (∑ F_A : StrictPartPow 0 n,
        if ∀ (r : Fin 0),
            (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then (1 : K) else 0) = 0 := fun n hn =>
    Finset.sum_eq_zero fun F _ => by have hF := F.2; simp at hF; omega
  have hsum_add : ∀ a b c : K, a = c → b = 0 → a + b = c := fun a b c ha hb => by rw [ha, hb, add_zero]
  refine hsum_add _ _ _ ?_ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun E'_B _ => ?_)
  · let b0 : ℕ := Int.toNat (((p ^ 0 : ℕ) : ℤ) * ((0 : ℕ) + (0 : ℕ)) + (E_B u : ℤ) + (E_B v : ℤ) +
      2 * (if u = o_c then ((0 : ℕ) : ℤ) * ((1 : ℕ) - 1)
        else if u ∈ (∅ : Finset (Fin S)) then -(1 : ℕ) else -1))
    refine Finset.sum_equiv (Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv
        (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun E'_B _ => ?_
    have hE'_val : ((Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv E'_B).1 = E'_B.1 := rfl
    have hcond_iff : (((0 : Fin (b0 / p ^ 0 + 1)).1 : ℤ) + (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1) ∧
          ((0 : Fin (b0 / p ^ 0 + 1)).1 + E'_B.1) % 2 = (E_B u + E_B v) % 2) ↔
        ((E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1) ∧
          E'_B.1 % 2 = (E_B u + E_B v) % 2) := by
      simp
    by_cases hcond : ((E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
        E'_B.1 % 2 = (E_B u + E_B v) % 2
    · have hcondL : (((0 : Fin (b0 / p ^ 0 + 1)).1 : ℤ) + (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
          ((0 : Fin (b0 / p ^ 0 + 1)).1 + E'_B.1) % 2 = (E_B u + E_B v) % 2 := hcond_iff.mpr hcond
      have hcondR : ((((Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv E'_B).1 : ℤ) ≤
            ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
          ((Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv E'_B).1 % 2 = (E_B u + E_B v) % 2 := hcond
      rw [if_pos hcondL, if_pos hcondR]
      have hFA : ∀ (n : ℕ), n = 0 →
          (∑ F_A : StrictPartPow 0 n,
            if ∀ (r : Fin 0),
                (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then (1 : K) else 0) = 1 := by
        rintro _ rfl
        let _ : Unique (StrictPartPow 0 0) :=
          { default := ⟨Fin.elim0, by simp⟩
            uniq := fun F => Subtype.ext (funext fun x => x.elim0) }
        rw [Fintype.sum_unique]; simp
      have hmul : ∀ a b c d : K, a = c → b = d → a * b = c * d := fun a b c d h1 h2 => by rw [h1, h2]
      refine hmul _ _ _ _ ?_ ?_
      · rw [hFA _ (Fin.val_zero _), mul_one]
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, hE'_val]; rfl
      · have hFB : ∀ (n₁ n₂ : ℕ), n₁ = n₂ →
            (∑ F_B : StrictPartPow (2 * R') n₁,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                    (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                    ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun x => if x = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else if x = v then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                      (fun x => if hx : x = u then ⟨F_B.1 sp', by simp [hx]⟩
                        else if hv' : x = v then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                        else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
              else 0) =
            (∑ F_B : StrictPartPow (2 * R') n₂,
              if twinParity F_B then
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                    (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                    ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun x => if x = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else if x = v then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                      (fun x => if hx : x = u then ⟨F_B.1 sp', by simp [hx]⟩
                        else if hv' : x = v then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                        else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
              else 0) := by
          rintro n₁ _ rfl
          refine Finset.sum_congr rfl fun F_B _ => ?_
          by_cases htp : twinParity F_B
          · have htp' : ∀ r : Fin R',
                (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := htp
            rw [if_pos htp', if_pos htp]
          · have htp' : ¬ ∀ r : Fin R',
                (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := htp
            rw [if_neg htp', if_neg htp]
        exact hFB _ _ hE'_val.symm
    · have hcondL : ¬ ((((0 : Fin (b0 / p ^ 0 + 1)).1 : ℤ) + (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
          ((0 : Fin (b0 / p ^ 0 + 1)).1 + E'_B.1) % 2 = (E_B u + E_B v) % 2) := fun h => hcond (hcond_iff.mp h)
      have hcondR : ¬ (((((Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv E'_B).1 : ℤ) ≤
            ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
          ((Fin.castOrderIso (congrArg (· + 1) hBcap)).toEquiv E'_B).1 % 2 = (E_B u + E_B v) % 2) := hcond
      rw [if_neg hcondL, if_neg hcondR]
  · by_cases hc : ((i.succ.1 : ℤ) + (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
        (i.succ.1 + E'_B.1) % 2 = (E_B u + E_B v) % 2
    · rw [if_pos hc, htail0 i.succ.1 (Nat.succ_pos _), mul_zero, zero_mul]
    · rw [if_neg hc]

private noncomputable def clearB_stepW (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (act : Finset (Fin S)) (v o_c : Fin S)
    (hv : v ∈ act) (ho : o_c ∈ act) (hvo : v ≠ o_c)
    (u : Fin S) (R' E_v E_u E'_B : ℕ)
    (I_v : StrictPartPow (2 * R') E_v) (I_u : StrictPartPow (2 * R') E_u)
    (F_u : StrictPartPow (2 * R') E'_B) : K :=
  let twoPt := Classical.choose cauchy_cluster_fusion
  let J : ℤ := if u = o_c then 0 else -1
  if (E'_B : ℤ) ≤ (E_u + E_v : ℤ) + 2 * J ∧ E'_B % 2 = (E_u + E_v) % 2 then
    clearB_wStep p K S ζ hζ act v o_c hv ho hvo u (((E'_B : ℤ) - (E_u + E_v : ℤ)) / 2) *
    (∏ sp' : Fin (2 * R'),
      (twoPt (∑ i ∈ F_u.1 sp', (2 * i + 1))
        (∑ i ∈ I_v.1 sp', (2 * i + 1))
        (∑ i ∈ I_u.1 sp', (2 * i + 1))
        ⟨I_u.1 sp', rfl⟩ ⟨I_v.1 sp', rfl⟩ ⟨F_u.1 sp', rfl⟩ : K))
  else 0

private noncomputable def clearB_evalAux (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S) :
    ∀ (k : ℕ) (act : Finset (Fin S)) (v_start : Fin S) (R' : ℕ)
      (E_B : Fin S → ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ),
      (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
      StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0) → K
  | 0, _, _, _, _, _, _, _, _ => 0
  | 1, act, v_start, R', E_B, seq, eSeq, I_B, F_o =>
    if hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c ∧ seq 0 = o_c then
      clearB_stepW p K S ζ hζ act v_start o_c hmem.1 hmem.2.1 hmem.2.2.1 o_c R'
        (E_B v_start) (E_B o_c) (eSeq 0) (I_B v_start) (I_B o_c)
        ⟨F_o.1, by simpa using F_o.2⟩
    else 0
  | k + 2, act, v_start, R', E_B, seq, eSeq, I_B, F_o =>
    if hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c then
      let u := seq 0
      ∑ F_1 : StrictPartPow (2 * R') (eSeq 0),
        if twinParity F_1 then
          clearB_stepW p K S ζ hζ act v_start o_c hmem.1 hmem.2.1 hmem.2.2 u R'
            (E_B v_start) (E_B u) (eSeq 0) (I_B v_start) (I_B u) F_1 *
          clearB_evalAux p K S ζ hζ o_c (k + 1) (act.erase v_start) u R'
            (fun w => if w = u then eSeq 0 else if w = v_start then 0 else E_B w)
            (fun t => seq t.succ) (fun t => eSeq t.succ)
            (fun w =>
              if hw : w = u then ⟨F_1.1, by simp [hw, F_1.2]⟩
              else if hv' : w = v_start then ⟨fun _ => ∅, by rw [if_neg hw, if_pos hv']; simp⟩
              else ⟨(I_B w).1, by simp [hw, hv', (I_B w).2]⟩)
            ⟨F_o.1, by simpa using F_o.2⟩
        else 0
    else 0

private lemma clearB_evalAux_congr (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S) :
    ∀ (k : ℕ) (act : Finset (Fin S)) (v_start : Fin S) (R' : ℕ)
      (E_B : Fin S → ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ)
      (I₁ I₂ : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
      (F_o : StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0)),
      (∀ u, (u = v_start ∨ u = o_c ∨ ∃ t : Fin k, t.1 + 1 < k ∧ seq t = u) → I₁ u = I₂ u) →
      clearB_evalAux p K S ζ hζ o_c k act v_start R' E_B seq eSeq I₁ F_o =
      clearB_evalAux p K S ζ hζ o_c k act v_start R' E_B seq eSeq I₂ F_o := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro act v_start R' E_B seq eSeq I₁ I₂ F_o hagree
      dsimp only [clearB_evalAux]
      by_cases hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c ∧ seq 0 = o_c
      · rw [dif_pos hmem, dif_pos hmem, hagree v_start (Or.inl rfl), hagree o_c (Or.inr (Or.inl rfl))]
      · rw [dif_neg hmem, dif_neg hmem]
    | succ k =>
      intro act v_start R' E_B seq eSeq I₁ I₂ F_o hagree
      dsimp only [clearB_evalAux]
      by_cases hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c
      · rw [dif_pos hmem, dif_pos hmem]
        refine Finset.sum_congr rfl fun F_1 _ => ?_
        by_cases htp : twinParity F_1
        · rw [if_pos htp, if_pos htp]
          have hv_eq := hagree v_start (Or.inl rfl)
          have hu_eq := hagree (seq 0) (Or.inr (Or.inr ⟨0, by dsimp; omega, rfl⟩))
          rw [hv_eq, hu_eq]; congr 1
          refine ih (act.erase v_start) (seq 0) R' _ (fun t => seq t.succ) (fun t => eSeq t.succ) _ _ _ ?_
          intro w hw
          by_cases hwu : w = seq 0
          · simp [hwu]
          · by_cases hwv : w = v_start
            · simp only [dif_neg hwu, dif_pos hwv]
            · simp only [dif_neg hwu, dif_neg hwv]
              rcases hw with hw1 | hw2 | ⟨t, ht, hst⟩
              · exact (hwu hw1).elim
              · subst hw2; exact Subtype.ext (congrArg (fun x : StrictPartPow (2 * R') (E_B w) => x.1) (hagree w (Or.inr (Or.inl rfl))))
              · subst hst
                have h12 : I₁ (seq t.succ) = I₂ (seq t.succ) :=
                  hagree (seq t.succ) (Or.inr (Or.inr ⟨t.succ, by dsimp; omega, rfl⟩))
                exact Subtype.ext (congrArg (fun x : StrictPartPow (2 * R') (E_B (seq t.succ)) => x.1) h12)
        · rw [if_neg htp, if_neg htp]
      · rw [dif_neg hmem, dif_neg hmem]

private lemma clearB_evalAux_bound (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S) :
    ∀ (k : ℕ) (act : Finset (Fin S)) (v_start : Fin S) (R' : ℕ)
      (E_B : Fin S → ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ)
      (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
      (F_o : StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0)),
      Function.Injective seq →
      (∀ t : Fin k, seq t ≠ v_start) →
      clearB_evalAux p K S ζ hζ o_c k act v_start R' E_B seq eSeq I_B F_o ≠ 0 →
      ∀ t : Fin k, eSeq t ≤ E_B v_start + ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 ≤ t.1), E_B (seq s) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ t; exact t.elim0
  | succ k ih =>
    cases k with
    | zero =>
      intro act v_start R' E_B seq eSeq I_B F_o _ _ hnz t
      dsimp only [clearB_evalAux] at hnz
      by_cases hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c ∧ seq 0 = o_c
      · rw [dif_pos hmem] at hnz
        have ht0 : t = 0 := Fin.ext (by omega)
        subst ht0
        dsimp only [clearB_stepW] at hnz
        by_cases hcond : (eSeq 0 : ℤ) ≤ (E_B o_c + E_B v_start : ℤ) + 2 * (if o_c = o_c then 0 else -1) ∧
            eSeq 0 % 2 = (E_B o_c + E_B v_start) % 2
        · have hle : eSeq 0 ≤ E_B o_c + E_B v_start := by simp at hcond; omega
          have hfilt : (Finset.univ.filter fun s : Fin 1 => s.1 ≤ (0 : Fin 1).1) = {0} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
          rw [hfilt, Finset.sum_singleton, hmem.2.2.2]; omega
        · rw [if_neg hcond] at hnz; exact (hnz rfl).elim
      · rw [dif_neg hmem] at hnz; exact (hnz rfl).elim
    | succ k =>
      intro act v_start R' E_B seq eSeq I_B F_o hinj hne hnz t
      dsimp only [clearB_evalAux] at hnz
      by_cases hmem : v_start ∈ act ∧ o_c ∈ act ∧ v_start ≠ o_c
      · rw [dif_pos hmem] at hnz
        obtain ⟨F_1, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        by_cases htp : twinParity F_1
        · rw [if_pos htp] at hterm
          have hsw_nz : clearB_stepW p K S ζ hζ act v_start o_c hmem.1 hmem.2.1 hmem.2.2 (seq 0) R'
              (E_B v_start) (E_B (seq 0)) (eSeq 0) (I_B v_start) (I_B (seq 0)) F_1 ≠ 0 :=
            left_ne_zero_of_mul hterm
          have hrec_nz := right_ne_zero_of_mul hterm
          have h0_le : eSeq 0 ≤ E_B (seq 0) + E_B v_start := by
            dsimp only [clearB_stepW] at hsw_nz
            by_cases hcond : (eSeq 0 : ℤ) ≤ (E_B (seq 0) + E_B v_start : ℤ) + 2 * (if seq 0 = o_c then 0 else -1) ∧
                eSeq 0 % 2 = (E_B (seq 0) + E_B v_start) % 2
            · by_cases hso : seq 0 = o_c
              · rw [if_pos hso] at hcond; omega
              · rw [if_neg hso] at hcond; omega
            · rw [if_neg hcond] at hsw_nz; exact (hsw_nz rfl).elim
          refine Fin.cases ?_ ?_ t
          · have hfilt : (Finset.univ.filter fun s : Fin (k + 2) => s.1 ≤ (0 : Fin (k + 2)).1) = {0} := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Nat.le_zero]
            rw [hfilt, Finset.sum_singleton]; omega
          · intro t'
            have hih := ih (act.erase v_start) (seq 0) R'
              (fun w => if w = seq 0 then eSeq 0 else if w = v_start then 0 else E_B w)
              (fun s => seq s.succ) (fun s => eSeq s.succ) _ _
              (fun a b hab => Fin.succ_injective _ (hinj hab))
              (fun s heq => (Fin.succ_ne_zero s) (hinj heq))
              hrec_nz t'
            change eSeq t'.succ ≤ (if seq 0 = seq 0 then eSeq 0 else if seq 0 = v_start then 0 else E_B (seq 0)) +
              ∑ s' ∈ Finset.univ.filter (fun s' : Fin (k + 1) => s'.1 ≤ t'.1),
                (if seq s'.succ = seq 0 then eSeq 0 else if seq s'.succ = v_start then 0 else E_B (seq s'.succ)) at hih
            rw [if_pos rfl] at hih
            have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : Fin (k + 2) => s.1 ≤ t'.succ.1), E_B (seq s)) =
                E_B (seq 0) + ∑ s' ∈ Finset.univ.filter (fun s' : Fin (k + 1) => s'.1 ≤ t'.1),
                  (if seq s'.succ = seq 0 then eSeq 0 else if seq s'.succ = v_start then 0 else E_B (seq s'.succ)) := by
              rw [Finset.sum_filter, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Nat.zero_le, ite_true]
              congr 1; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun s' _ => ?_
              have hne0 : seq s'.succ ≠ seq 0 := fun h => (Fin.succ_ne_zero s') (hinj h)
              have hnev : seq s'.succ ≠ v_start := hne s'.succ
              simp [Fin.val_succ, hne0, hnev]
            rw [hsum_eq]; omega
        · rw [if_neg htp] at hterm; exact (hterm rfl).elim
      · rw [dif_neg hmem] at hnz; exact (hnz rfl).elim

private noncomputable def clearB_pfaff_after {S : ℕ} {K : Type} [Field K]
    (ζ : Fin S → K) (R' : ℕ) (o_c v_start : Fin S)
    (E_B : Fin S → ℕ) (I_B : ∀ w : Fin S, StrictPartPow (2 * R') (E_B w))
    {k : ℕ} (seq : Fin (k + 1) → Fin S) {eo : ℕ} (F_o : StrictPartPow (2 * R') eo) : K :=
  ∏ sp' : Fin (2 * R'),
    pfaffianList (cauchyPairEntry ζ)
      (cauchyVerts
        (m := fun w =>
          if w = o_c then ∑ i ∈ F_o.1 sp', (2 * i + 1)
          else if w = v_start ∨ ∃ t : Fin (k + 1), t.1 < k ∧ seq t = w then 0
          else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
        (fun w =>
          if ho' : w = o_c then ⟨F_o.1 sp', by simp [ho']⟩
          else if hcl : w = v_start ∨ ∃ t : Fin (k + 1), t.1 < k ∧ seq t = w then
            ⟨∅, by rw [if_neg ho', if_pos hcl]; simp⟩
          else ⟨(I_B w).1 sp', by simp [ho', hcl]⟩))

private abbrev clearB_valid {S : ℕ} (act : Finset (Fin S)) (v_start o_c : Fin S)
    (E_B : Fin S → ℕ) {k E_tot : ℕ}
    (seq : Fin (k + 1) → Fin S) (eSeq : Fin (k + 1) → Fin (E_tot + 1)) : Prop :=
  Function.Injective seq ∧
  (∀ t : Fin (k + 1), seq t ∈ act.erase v_start) ∧
  seq ⟨k, by omega⟩ = o_c ∧
  (∀ t : Fin (k + 1), t.1 < k → seq t ≠ o_c) ∧
  (eSeq ⟨k, by omega⟩).1 ≤
    E_B o_c + E_B v_start +
      ∑ t ∈ Finset.univ.filter (fun t : Fin (k + 1) => t.1 < k), E_B (seq t)

private lemma clearB_pfaff_after_cons {S : ℕ} {K : Type} [Field K]
    (ζ : Fin S → K) (R' : ℕ) (o_c v_start u : Fin S) (hu_nev : u ≠ v_start)
    (E_B : Fin S → ℕ) (I_B : ∀ w : Fin S, StrictPartPow (2 * R') (E_B w))
    {e0 : ℕ} (F_1 : StrictPartPow (2 * R') e0)
    {k : ℕ} (seq' : Fin (k + 1) → Fin S) {eo : ℕ} (F_o : StrictPartPow (2 * R') eo) :
    let E'_fn : Fin S → ℕ := fun w => if w = u then e0 else if w = v_start then 0 else E_B w
    let I'_B : ∀ w : Fin S, StrictPartPow (2 * R') (E'_fn w) := fun w =>
      if hw : w = u then ⟨F_1.1, by simp [E'_fn, hw, F_1.2]⟩
      else if hv' : w = v_start then ⟨fun _ => ∅, by dsimp only [E'_fn]; rw [if_neg hw, if_pos hv']; simp⟩
      else ⟨(I_B w).1, by simp [E'_fn, hw, hv', (I_B w).2]⟩
    clearB_pfaff_after ζ R' o_c u E'_fn I'_B seq' F_o =
    clearB_pfaff_after ζ R' o_c v_start E_B I_B (Fin.cons (α := fun _ => Fin S) u seq') F_o := by
  intro E'_fn I'_B
  unfold clearB_pfaff_after
  refine Finset.prod_congr rfl fun sp' _ => ?_
  congr 1; unfold cauchyVerts; congr 1; funext w; congr 2
  have hcl_iff : (w = v_start ∨ ∃ t : Fin (k + 2), t.1 < k + 1 ∧ Fin.cons (α := fun _ => Fin S) u seq' t = w) ↔
      (w = v_start ∨ w = u ∨ ∃ t : Fin (k + 1), t.1 < k ∧ seq' t = w) := by
    constructor
    · rintro (rfl | ⟨t, ht, hst⟩)
      · exact Or.inl rfl
      · revert ht hst
        refine Fin.cases ?_ (fun t' => ?_) t
        · intro _ hst; exact Or.inr (Or.inl hst.symm)
        · intro ht hst; exact Or.inr (Or.inr ⟨t', by have ht' : t'.1 + 1 < k + 1 := ht; omega, hst⟩)
    · rintro (rfl | rfl | ⟨t', ht', rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact Or.inr ⟨t'.succ, by simp only [Fin.val_succ]; omega, rfl⟩
  dsimp only
  by_cases hwo : w = o_c
  · simp [hwo]
  · rw [dif_neg hwo, dif_neg hwo]
    by_cases hwv : w = v_start
    · rw [dif_pos (Or.inl hwv)]
      by_cases hcl1 : w = u ∨ ∃ t : Fin (k + 1), t.1 < k ∧ seq' t = w
      · rw [dif_pos hcl1]
      · rw [dif_neg hcl1]; dsimp only [I'_B]
        rw [dif_neg (by rw [hwv]; exact hu_nev.symm), dif_pos hwv]
    · by_cases hwu : w = u
      · rw [dif_pos (Or.inl hwu), dif_pos (hcl_iff.mpr (Or.inr (Or.inl hwu)))]
      · by_cases hex : ∃ t : Fin (k + 1), t.1 < k ∧ seq' t = w
        · rw [dif_pos (Or.inr hex), dif_pos (hcl_iff.mpr (Or.inr (Or.inr hex)))]
        · have hnot1 : ¬ (w = u ∨ ∃ t : Fin (k + 1), t.1 < k ∧ seq' t = w) := by rintro (h | h); exact hwu h; exact hex h
          have hnot2 : ¬ (w = v_start ∨ ∃ t : Fin (k + 2), t.1 < k + 1 ∧ Fin.cons (α := fun _ => Fin S) u seq' t = w) := by
            rw [hcl_iff]; rintro (h | h | h); exact hwv h; exact hwu h; exact hex h
          rw [dif_neg hnot1, dif_neg hnot2]; dsimp only [I'_B]; rw [dif_neg hwu, dif_neg hwv]

private lemma fin_cons_at_succ {α : Type*} {n k : ℕ} (a : α) (f : Fin (n + 1) → α)
    (hk : k < n + 1) (hk' : k + 1 < n + 2) :
    Fin.cons (α := fun _ => α) a f ⟨k + 1, hk'⟩ = f ⟨k, hk⟩ :=
  Fin.cons_succ (α := fun _ => α) a f ⟨k, hk⟩

private lemma clearB_step_expand (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S)
    (act : Finset (Fin S)) (v_start u : Fin S)
    (hv : v_start ∈ act) (ho : o_c ∈ act) (hne : v_start ≠ o_c)
    (hu_mem : u ∈ (act.erase v_start).erase o_c)
    (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ w : Fin S, StrictPartPow (2 * R') (E_B w))
    (hsupp : ∀ w : Fin S, w ∉ act → E_B w = 0)
    (htwin : ∀ w : Fin S, twinParity (I_B w))
    (hIH : ∀ (E'_fn : Fin S → ℕ) (I'_B : ∀ w : Fin S, StrictPartPow (2 * R') (E'_fn w)),
      (∀ w : Fin S, w ∉ act.erase v_start → E'_fn w = 0) →
      (∀ w : Fin S, twinParity (I'_B w)) →
      let E'_tot : ℕ := ∑ w ∈ act.erase v_start, E'_fn w
      (∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry ζ)
          (cauchyVerts (m := fun w => ∑ i ∈ (I'_B w).1 sp', (2 * i + 1))
            (fun w => ⟨(I'_B w).1 sp', rfl⟩))) =
      ∑ k : Fin S, ∑ seq : Fin (k.1 + 1) → Fin S, ∑ eSeq : Fin (k.1 + 1) → Fin (E'_tot + 1),
        if clearB_valid (act.erase v_start) u o_c E'_fn seq eSeq then
          ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k.1, by omega⟩).1,
            if twinParity F_o then
              clearB_evalAux p K S ζ hζ o_c (k.1 + 1) (act.erase v_start) u R' E'_fn seq (fun t => (eSeq t).1) I'_B
                ⟨F_o.1, by simp [F_o.2]⟩ *
              clearB_pfaff_after ζ R' o_c u E'_fn I'_B seq F_o
            else 0
        else 0)
    (e0 : Fin ((∑ w ∈ act, E_B w) + 1)) :
    let E_tot : ℕ := ∑ w ∈ act, E_B w
    (∑ F_1 : StrictPartPow (2 * R') e0.1,
      if twinParity F_1 then
        clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
          (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts
              (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
              (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
      else 0) =
    ∑ k' : Fin (S - 1),
      ∑ seq' : Fin (k'.1 + 1) → Fin S,
        ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
          let seq : Fin (k'.1 + 2) → Fin S := Fin.cons (α := fun _ => Fin S) u seq'
          let eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1) := Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq'
          if clearB_valid act v_start o_c E_B seq eSeq then
            ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
              if twinParity F_o then
                clearB_evalAux p K S ζ hζ o_c (k'.1 + 2) act v_start R' E_B seq (fun t => (eSeq t).1) I_B
                  ⟨F_o.1, by simp [F_o.2]⟩ *
                clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
              else 0
          else 0 := by
  intro E_tot
  have hu_neo : u ≠ o_c := (Finset.mem_erase.mp hu_mem).1
  have hu_act' : u ∈ act.erase v_start := (Finset.mem_erase.mp hu_mem).2
  have hu_nev : u ≠ v_start := (Finset.mem_erase.mp hu_act').1
  have hS_pos : 0 < S := Fin.pos v_start
  by_cases he0_le : e0.1 ≤ E_B u + E_B v_start
  · let E'_fn : Fin S → ℕ := fun w => if w = u then e0.1 else if w = v_start then 0 else E_B w
    have hE'_tot_le : (∑ w ∈ act.erase v_start, E'_fn w) ≤ ∑ w ∈ act, E_B w := by
      have h1 := Finset.add_sum_erase act E_B hv
      have h2 := Finset.add_sum_erase (act.erase v_start) E_B hu_act'
      have h3 := Finset.add_sum_erase (act.erase v_start) E'_fn hu_act'
      have hu_eq : E'_fn u = e0.1 := by simp [E'_fn]
      have hrest : (∑ w ∈ (act.erase v_start).erase u, E'_fn w) =
          ∑ w ∈ (act.erase v_start).erase u, E_B w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw1 := (Finset.mem_erase.mp hw).1
        have hw2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [E'_fn, hw1, hw2]
      omega
    have hstep_F1 : ∀ F_1 : StrictPartPow (2 * R') e0.1, twinParity F_1 →
        let I'_B : ∀ w : Fin S, StrictPartPow (2 * R') (E'_fn w) := fun w =>
          if hw : w = u then ⟨F_1.1, by simp [E'_fn, hw, F_1.2]⟩
          else if hv' : w = v_start then ⟨fun _ => ∅, by dsimp only [E'_fn]; rw [if_neg hw, if_pos hv']; simp⟩
          else ⟨(I_B w).1, by simp [E'_fn, hw, hv', (I_B w).2]⟩
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts
              (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
              (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                else ⟨(I_B x).1 sp', by simp [hx, hv']⟩))) =
        ∑ k' : Fin (S - 1), ∑ seq' : Fin (k'.1 + 1) → Fin S, ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
          let seq : Fin (k'.1 + 2) → Fin S := Fin.cons (α := fun _ => Fin S) u seq'
          let eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1) := Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq'
          if clearB_valid act v_start o_c E_B seq eSeq then
            ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
              if twinParity F_o then
                clearB_evalAux p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R' E'_fn
                  seq' (fun t => (eSeq' t).1) I'_B ⟨F_o.1, by
                    have hl : eSeq ⟨k'.1 + 1, by omega⟩ = eSeq' ⟨k'.1, Nat.lt_succ_self _⟩ :=
                      fin_cons_at_succ e0 eSeq' (Nat.lt_succ_self _) (by omega)
                    simpa [hl] using F_o.2⟩ *
                clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
              else 0
          else 0 := by
      intro F_1 htp1 I'_B
      have hsupp' : ∀ w : Fin S, w ∉ act.erase v_start → E'_fn w = 0 := by
        intro w hw; dsimp only [E'_fn]
        by_cases hwu : w = u
        · subst hwu; exact (hw hu_act').elim
        · rw [if_neg hwu]
          by_cases hwv : w = v_start
          · rw [if_pos hwv]
          · rw [if_neg hwv]; exact hsupp w (fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩))
      have htwin' : ∀ w : Fin S, twinParity (I'_B w) := fun w => by
        dsimp only [I'_B]
        by_cases hw : w = u
        · rw [dif_pos hw]; exact htp1
        · rw [dif_neg hw]
          by_cases hv' : w = v_start
          · rw [dif_pos hv']; intro r; simp
          · rw [dif_neg hv']; exact htwin w
      have hpf_eq : (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts
              (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
              (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                else ⟨(I_B x).1 sp', by simp [hx, hv']⟩))) =
          ∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I'_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I'_B w).1 sp', rfl⟩)) := by
        refine Finset.prod_congr rfl fun sp' _ => ?_
        congr 1; unfold cauchyVerts; congr 1; funext x; congr 2; dsimp only [I'_B]
        by_cases hx : x = u
        · rw [dif_pos hx, dif_pos hx]
        · rw [dif_neg hx, dif_neg hx]
          by_cases hv' : x = v_start
          · rw [dif_pos hv', dif_pos hv']
          · rw [dif_neg hv', dif_neg hv']
      rw [hpf_eq, hIH E'_fn I'_B hsupp' htwin']
      let E'_tot := ∑ w ∈ act.erase v_start, E'_fn w
      let embK : Fin (S - 1) ↪ Fin S :=
        ⟨fun k' => ⟨k'.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embK))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun seq' _ => ?_
        let embE : (Fin (k'.1 + 1) → Fin (E'_tot + 1)) ↪ (Fin (k'.1 + 1) → Fin (E_tot + 1)) :=
          ⟨fun f t => ⟨(f t).1, by have := (f t).2; omega⟩,
           fun a b h => funext fun t => Fin.ext (by simpa using congrArg Fin.val (congrFun h t))⟩
        let seq : Fin (k'.1 + 2) → Fin S := Fin.cons (α := fun _ => Fin S) u seq'
        have hcond_equiv :
            (Function.Injective seq ∧ (∀ t, seq t ∈ act.erase v_start) ∧
              seq ⟨k'.1 + 1, by omega⟩ = o_c ∧ (∀ t, t.1 < k'.1 + 1 → seq t ≠ o_c)) ↔
            (Function.Injective seq' ∧ (∀ t, seq' t ∈ (act.erase v_start).erase u) ∧
              seq' ⟨k'.1, by change k'.1 < k'.1 + 1; omega⟩ = o_c ∧ (∀ t, t.1 < k'.1 → seq' t ≠ o_c)) := by
          have hseq_last : seq ⟨k'.1 + 1, by omega⟩ = seq' ⟨k'.1, by change k'.1 < k'.1 + 1; omega⟩ :=
            fin_cons_at_succ u seq' (by change k'.1 < k'.1 + 1; omega) (by change k'.1 + 1 < k'.1 + 2; omega)
          constructor
          · rintro ⟨hinj, hmem, hlast, hno⟩
            refine ⟨fun a b h => Fin.succ_injective _ (hinj h), fun t =>
              Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero t (hinj h), hmem t.succ⟩,
              by rw [← hseq_last]; exact hlast, fun t ht => hno t.succ (Nat.succ_lt_succ ht)⟩
          · rintro ⟨hinj, hmem, hlast, hno⟩
            refine ⟨fun a b h => ?_, fun t => Fin.cases hu_act' (fun t' => (Finset.mem_erase.mp (hmem t')).2) t,
              by rw [hseq_last]; exact hlast, fun t ht => ?_⟩
            · revert h
              refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
              · intro _; rfl
              · intro h; exact ((Finset.mem_erase.mp (hmem b')).1 h.symm).elim
              · intro h; exact ((Finset.mem_erase.mp (hmem a')).1 h).elim
              · intro h; exact congrArg Fin.succ (hinj h)
            · revert ht
              refine Fin.cases (fun _ => hu_neo) (fun t' ht => hno t' (by simp only [Fin.val_succ] at ht; omega)) t
        have hsum_filt_eq : Function.Injective seq' → (∀ t, seq' t ∈ (act.erase v_start).erase u) →
            (E'_fn o_c + E'_fn u + ∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 1) => t.1 < k'.1), E'_fn (seq' t)) =
            (E_B o_c + e0.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 1) => t.1 < k'.1), E_B (seq' t)) := by
          intro _ hmem
          have ho_fn : E'_fn o_c = E_B o_c := by simp [E'_fn, hu_neo.symm, hne.symm]
          have hu_fn : E'_fn u = e0.1 := by simp [E'_fn]
          rw [ho_fn, hu_fn]; congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          have h1 := (Finset.mem_erase.mp (hmem t)).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (hmem t)).2).1
          simp [E'_fn, h1, h2]
        have hsum_big_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 2) => t.1 < k'.1 + 1), E_B (seq t)) =
            E_B u + ∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 1) => t.1 < k'.1), E_B (seq' t) := by
          rw [Finset.sum_filter, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, seq, Fin.cons_zero]
          congr 1; rw [Finset.sum_filter]; simp [Fin.val_succ]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embE))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun eSeq' _ => ?_
          have hembK : (embK k').1 = k'.1 := rfl
          have hembE : ∀ t, (embE eSeq' t).1 = (eSeq' t).1 := fun _ => rfl
          by_cases hbase : Function.Injective seq' ∧ (∀ t, seq' t ∈ (act.erase v_start).erase u) ∧
              seq' ⟨k'.1, by change k'.1 < k'.1 + 1; omega⟩ = o_c ∧ (∀ t, t.1 < k'.1 → seq' t ≠ o_c)
          · have hbase2 := hcond_equiv.mpr hbase
            have hlast_eq : (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 (embE eSeq')
                ⟨k'.1 + 1, by omega⟩).1 = (eSeq' ⟨k'.1, Nat.lt_succ_self _⟩).1 := rfl
            by_cases hle_small : (eSeq' ⟨k'.1, Nat.lt_succ_self _⟩).1 ≤
                E'_fn o_c + E'_fn u + ∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 1) => t.1 < k'.1), E'_fn (seq' t)
            · have hle_big : (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 (embE eSeq')
                  ⟨k'.1 + 1, by omega⟩).1 ≤
                  E_B o_c + E_B v_start + ∑ t ∈ Finset.univ.filter (fun t : Fin (k'.1 + 2) => t.1 < k'.1 + 1), E_B (seq t) := by
                rw [hlast_eq, hsum_big_eq]
                rw [hsum_filt_eq hbase.1 hbase.2.1] at hle_small; omega
              rw [if_pos ⟨hbase2.1, hbase2.2.1, hbase2.2.2.1, hbase2.2.2.2, hle_big⟩,
                  if_pos ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hle_small⟩]
              refine Finset.sum_congr rfl fun F_o _ => ?_
              change (if twinParity F_o then _ else 0) = if twinParity F_o then _ else 0
              by_cases htp : twinParity F_o
              · rw [if_pos htp, if_pos htp]
                congr 1; exact (clearB_pfaff_after_cons ζ R' o_c v_start u hu_nev E_B I_B F_1 seq' F_o).symm
              · rw [if_neg htp, if_neg htp]
            · have hnot_small : ¬ clearB_valid (act.erase v_start) u o_c E'_fn seq' eSeq' :=
                fun h => hle_small h.2.2.2.2
              by_cases hbig : clearB_valid act v_start o_c E_B seq (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 (embE eSeq'))
              · rw [if_pos hbig, if_neg hnot_small]
                refine Finset.sum_eq_zero fun F_o _ => ?_
                by_cases htp : twinParity F_o
                · rw [if_pos htp]
                  have h0 : clearB_evalAux p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R' E'_fn
                      seq' (fun t => (embE eSeq' t).1) I'_B ⟨F_o.1, by
                        have hl := fin_cons_at_succ e0 (embE eSeq') (Nat.lt_succ_self _) (by omega)
                        simpa [hl] using F_o.2⟩ = 0 := by
                    by_contra hnz
                    have hbd := clearB_evalAux_bound p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R'
                      E'_fn seq' (fun t => (embE eSeq' t).1) I'_B ⟨F_o.1, by
                        have hl := fin_cons_at_succ e0 (embE eSeq') (Nat.lt_succ_self _) (by omega)
                        simpa [hl] using F_o.2⟩
                      hbase.1 (fun t => (Finset.mem_erase.mp (hbase.2.1 t)).1) hnz ⟨k'.1, Nat.lt_succ_self _⟩
                    have hfilt_eq : (∑ s ∈ Finset.univ.filter (fun s : Fin (k'.1 + 1) => s.1 ≤ k'.1), E'_fn (seq' s)) =
                        E'_fn o_c + ∑ s ∈ Finset.univ.filter (fun s : Fin (k'.1 + 1) => s.1 < k'.1), E'_fn (seq' s) := by
                      have hlt_ins : (Finset.univ.filter fun s : Fin (k'.1 + 1) => s.1 ≤ k'.1) =
                          insert ⟨k'.1, Nat.lt_succ_self _⟩ (Finset.univ.filter fun s : Fin (k'.1 + 1) => s.1 < k'.1) := by
                        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
                      rw [hlt_ins, Finset.sum_insert (by simp), hbase.2.2.1]
                    simp only [hembE] at hbd; rw [hfilt_eq] at hbd; omega
                  rw [h0, zero_mul]
                · rw [if_neg htp]
              · rw [if_neg hbig, if_neg hnot_small]
          · have hnot1 : ¬ clearB_valid act v_start o_c E_B seq (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 (embE eSeq')) :=
              fun h => hbase (hcond_equiv.mp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
            have hnot2 : ¬ clearB_valid (act.erase v_start) u o_c E'_fn seq' eSeq' :=
              fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            rw [if_neg hnot1, if_neg hnot2]
        · intro eSeq' _ hnot
          by_cases hbig : clearB_valid act v_start o_c E_B seq (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq')
          · rw [if_pos hbig]
            have hbase := hcond_equiv.mp ⟨hbig.1, hbig.2.1, hbig.2.2.1, hbig.2.2.2.1⟩
            refine Finset.sum_eq_zero fun F_o _ => ?_
            by_cases htp : twinParity F_o
            · rw [if_pos htp]
              have h0 : clearB_evalAux p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R' E'_fn
                  seq' (fun t => (eSeq' t).1) I'_B ⟨F_o.1, by
                    have hl : Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq' ⟨k'.1 + 1, by omega⟩ = eSeq' ⟨k'.1, Nat.lt_succ_self _⟩ :=
                      fin_cons_at_succ e0 eSeq' (Nat.lt_succ_self _) (by omega)
                    simpa [hl] using F_o.2⟩ = 0 := by
                by_contra hnz
                have hbd := clearB_evalAux_bound p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R'
                  E'_fn seq' (fun t => (eSeq' t).1) I'_B ⟨F_o.1, by
                    have hl : Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq' ⟨k'.1 + 1, by omega⟩ = eSeq' ⟨k'.1, Nat.lt_succ_self _⟩ :=
                      fin_cons_at_succ e0 eSeq' (Nat.lt_succ_self _) (by omega)
                    simpa [hl] using F_o.2⟩
                  hbase.1 (fun t => (Finset.mem_erase.mp (hbase.2.1 t)).1) hnz
                apply hnot
                refine Finset.mem_map.mpr ⟨fun t => ⟨(eSeq' t).1, by
                  have h1 := hbd t
                  have h2 : E'_fn u + ∑ s ∈ Finset.univ.filter (fun s : Fin (k'.1 + 1) => s.1 ≤ t.1), E'_fn (seq' s) ≤ E'_tot := by
                    dsimp only [E'_tot]
                    rw [← Finset.add_sum_erase _ _ hu_act']
                    have hsub : (Finset.univ.filter fun s : Fin (k'.1 + 1) => s.1 ≤ t.1).image seq' ⊆ (act.erase v_start).erase u := by
                      intro x hx; rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩; exact hbase.2.1 s
                    have himg := Finset.sum_image (f := E'_fn) (g := seq')
                      (s := Finset.univ.filter fun s : Fin (k'.1 + 1) => s.1 ≤ t.1) (fun a _ b _ h => hbase.1 h)
                    have hle := Finset.sum_le_sum_of_subset hsub (f := E'_fn)
                    omega
                  omega⟩, Finset.mem_univ _, funext fun t => Fin.ext rfl⟩
              rw [h0, zero_mul]
            · rw [if_neg htp]
          · rw [if_neg hbig]
      · intro k' _ hnot
        have hk_last : k'.1 = S - 1 := by
          by_contra hne'; apply hnot
          exact Finset.mem_map.mpr ⟨⟨k'.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        refine Finset.sum_eq_zero fun seq' _ => Finset.sum_eq_zero fun eSeq' _ => ?_
        rw [if_neg]; rintro ⟨hinj, hmem, _, _, _⟩
        have hcard_le : Fintype.card (Fin (k'.1 + 1)) ≤ ((act.erase v_start).erase u).card := by
          have hsub : Finset.univ.image seq' ⊆ (act.erase v_start).erase u := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hmem t
          calc Fintype.card (Fin (k'.1 + 1)) = (Finset.univ.image seq').card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
            _ ≤ ((act.erase v_start).erase u).card := Finset.card_le_card hsub
        have hact_le : act.card ≤ S := by simpa using Finset.card_le_univ act
        have h1 := Finset.card_erase_of_mem hv
        have h2 := Finset.card_erase_of_mem hu_act'
        simp only [Fintype.card_fin] at hcard_le; omega
    -- Substitute `hstep_F1` and pull `∑ F_1` INSIDE `∑ k', ∑ seq', ∑ eSeq', ∑ F_o`!
    have hconv : (∑ F_1 : StrictPartPow (2 * R') e0.1,
        if twinParity F_1 then
          clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
            (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                  else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                  else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                  else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
        else 0) =
        ∑ F_1 : StrictPartPow (2 * R') e0.1,
          ∑ k' : Fin (S - 1), ∑ seq' : Fin (k'.1 + 1) → Fin S, ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
            let seq : Fin (k'.1 + 2) → Fin S := Fin.cons (α := fun _ => Fin S) u seq'
            let eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1) := Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq'
            if clearB_valid act v_start o_c E_B seq eSeq then
              ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
                if twinParity F_o then
                  (if twinParity F_1 then
                    clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
                      (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 *
                    clearB_evalAux p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R' E'_fn
                      seq' (fun t => (eSeq' t).1)
                      (fun w => if hw : w = u then ⟨F_1.1, by simp [E'_fn, hw, F_1.2]⟩
                        else if hv' : w = v_start then ⟨fun _ => ∅, by dsimp only [E'_fn]; rw [if_neg hw, if_pos hv']; simp⟩
                        else ⟨(I_B w).1, by simp [E'_fn, hw, hv', (I_B w).2]⟩)
                      ⟨F_o.1, by
                        have hl : eSeq ⟨k'.1 + 1, by omega⟩ = eSeq' ⟨k'.1, Nat.lt_succ_self _⟩ :=
                          fin_cons_at_succ e0 eSeq' (Nat.lt_succ_self _) (by omega)
                        simpa [hl] using F_o.2⟩
                  else 0) *
                  clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
                else 0
            else 0 := by
      refine Finset.sum_congr rfl fun F_1 _ => ?_
      by_cases htp1 : twinParity F_1
      · rw [if_pos htp1, hstep_F1 F_1 htp1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun seq' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun eSeq' _ => ?_
        by_cases hc : clearB_valid act v_start o_c E_B (Fin.cons (α := fun _ => Fin S) u seq')
            (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq')
        · rw [if_pos hc, if_pos hc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun F_o _ => ?_
          by_cases htp2 : twinParity F_o
          · rw [if_pos htp2, if_pos htp2, if_pos htp1, mul_assoc]
          · rw [if_neg htp2, if_neg htp2, mul_zero]
        · rw [if_neg hc, if_neg hc, mul_zero]
      · rw [if_neg htp1]; symm
        refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun seq' _ =>
          Finset.sum_eq_zero fun eSeq' _ => ?_
        dsimp only; split_ifs with hc
        · refine Finset.sum_eq_zero fun F_o _ => ?_; split_ifs <;> simp
        · rfl
    rw [hconv]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun seq' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun eSeq' _ => ?_
    by_cases hc : clearB_valid act v_start o_c E_B (Fin.cons (α := fun _ => Fin S) u seq')
        (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq')
    · let body (F_1 : StrictPartPow (2 * R') e0.1)
          (F_o : StrictPartPow (2 * R') (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq' ⟨k'.1 + 1, Nat.lt_succ_self (k'.1 + 1)⟩).1) : K :=
        if twinParity F_o then
          (if twinParity F_1 then
            clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
              (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 *
            clearB_evalAux p K S ζ hζ o_c (k'.1 + 1) (act.erase v_start) u R' E'_fn
              seq' (fun t => (eSeq' t).1)
              (fun w => if hw : w = u then ⟨F_1.1, by simp [E'_fn, hw, F_1.2]⟩
                else if hv' : w = v_start then ⟨fun _ => ∅, by dsimp only [E'_fn]; rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_B w).1, by simp [E'_fn, hw, hv', (I_B w).2]⟩)
              ⟨F_o.1, by
                have hl : Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq' ⟨k'.1 + 1, Nat.lt_succ_self (k'.1 + 1)⟩ = eSeq' ⟨k'.1, Nat.lt_succ_self _⟩ :=
                  fin_cons_at_succ e0 eSeq' (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                simpa [hl] using F_o.2⟩
          else 0) *
          clearB_pfaff_after ζ R' o_c v_start E_B I_B (Fin.cons (α := fun _ => Fin S) u seq') F_o
        else 0
      trans (∑ F_1, ∑ F_o, body F_1 F_o)
      · refine Finset.sum_congr rfl fun F_1 _ => if_pos hc
      · rw [if_pos hc, Finset.sum_comm (f := body)]
        refine Finset.sum_congr rfl fun F_o _ => ?_
        dsimp only [body]
        by_cases htp : twinParity F_o
        · simp only [if_pos htp, ← Finset.sum_mul]; congr 1
          symm; conv_lhs => unfold clearB_evalAux
          rw [dif_pos ⟨hv, ho, hne⟩]; rfl
        · simp [if_neg htp]
    · rw [if_neg hc]; exact Finset.sum_eq_zero fun F_1 _ => if_neg hc
  · -- `e0.1 > E_B u + E_B v_start`: `clearB_stepW = 0` on BOTH sides!
    have hsw0 : ∀ F_1, clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
        (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 = 0 := fun F_1 => by
      dsimp only [clearB_stepW]; rw [if_neg]; rintro ⟨hle, _⟩; rw [if_neg hu_neo] at hle; omega
    trans (0 : K)
    · exact Finset.sum_eq_zero fun F_1 _ => by
        by_cases htp : twinParity F_1
        · rw [if_pos htp, hsw0, zero_mul]
        · rw [if_neg htp]
    · symm
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun seq' _ => Finset.sum_eq_zero fun eSeq' _ => ?_
      by_cases hc : clearB_valid act v_start o_c E_B (Fin.cons (α := fun _ => Fin S) u seq')
          (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq')
      · rw [if_pos hc]
        refine Finset.sum_eq_zero fun F_o _ => ?_
        by_cases htp : twinParity F_o
        · rw [if_pos htp]
          have h0 : clearB_evalAux p K S ζ hζ o_c (k'.1 + 2) act v_start R' E_B
              (Fin.cons (α := fun _ => Fin S) u seq')
              (fun t => (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq' t).1) I_B
              ⟨F_o.1, by simp [F_o.2]⟩ = 0 := by
            conv_lhs => unfold clearB_evalAux
            rw [dif_pos ⟨hv, ho, hne⟩]
            exact Finset.sum_eq_zero fun F_1 _ => by
              by_cases h1 : twinParity F_1
              · rw [if_pos h1]; exact mul_eq_zero_of_left (hsw0 F_1) _
              · rw [if_neg h1]
          rw [h0, zero_mul]
        · rw [if_neg htp]
      · rw [if_neg hc]

private lemma clearB_k0_case (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S)
    (act : Finset (Fin S)) (v_start : Fin S) (hv : v_start ∈ act) (ho : o_c ∈ act) (hne : v_start ≠ o_c)
    (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) :
    let E_tot : ℕ := ∑ u ∈ act, E_B u
    (∑ E'_B : Fin (Int.toNat (((E_B o_c : ℤ) + (E_B v_start : ℤ)) + 2 * (if o_c = o_c then 0 else -1)) + 1),
      if (E'_B.1 : ℤ) ≤ ((E_B o_c : ℤ) + (E_B v_start : ℤ)) + 2 * (if o_c = o_c then 0 else -1) ∧
          E'_B.1 % 2 = (E_B o_c + E_B v_start) % 2 then
        clearB_wStep p K S ζ hζ act v_start o_c hv ho hne o_c
          (((E'_B.1 : ℤ) - ((E_B o_c : ℤ) + (E_B v_start : ℤ))) / 2) *
        (∑ F_B : StrictPartPow (2 * R') E'_B.1,
          if twinParity F_B then
            (∏ sp' : Fin (2 * R'),
              (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ (I_B v_start).1 sp', (2 * i + 1))
                (∑ i ∈ (I_B o_c).1 sp', (2 * i + 1))
                ⟨(I_B o_c).1 sp', rfl⟩ ⟨(I_B v_start).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun x => if x = o_c then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                  (fun x => if hx : x = o_c then ⟨F_B.1 sp', by simp [hx]⟩
                    else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                    else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
          else 0)
      else 0) =
    ∑ seq : Fin 1 → Fin S, ∑ eSeq : Fin 1 → Fin (E_tot + 1),
      if clearB_valid act v_start o_c E_B seq eSeq then
        ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨0, by omega⟩).1,
          if twinParity F_o then
            clearB_evalAux p K S ζ hζ o_c 1 act v_start R' E_B seq (fun t => (eSeq t).1) I_B
              ⟨F_o.1, by simp [F_o.2]⟩ *
            clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
          else 0
      else 0 := by
  intro E_tot
  have ho_mem : o_c ∈ act.erase v_start := Finset.mem_erase.mpr ⟨hne.symm, ho⟩
  have hEo_le : E_B o_c + E_B v_start ≤ E_tot := by
    dsimp only [E_tot]
    have h1 := Finset.add_sum_erase act E_B hv
    have h2 := Finset.add_sum_erase (act.erase v_start) E_B ho_mem
    omega
  have hsum1 : ∀ {α : Type} [Fintype α] (g : (Fin 1 → α) → K),
      (∑ f : Fin 1 → α, g f) = ∑ a : α, g (fun _ => a) := fun g =>
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) _).symm g).symm
  rw [hsum1]
  rw [Finset.sum_eq_single o_c]
  · rw [hsum1]
    let B0 := Int.toNat (((E_B o_c : ℤ) + (E_B v_start : ℤ)) + 2 * (if o_c = o_c then 0 else -1))
    have hB0_eq : B0 = E_B o_c + E_B v_start := by dsimp only [B0]; simp; omega
    let emb : Fin (B0 + 1) ↪ Fin (E_tot + 1) :=
      ⟨fun e => ⟨e.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun E'_B _ => ?_
      have hfilt : (Finset.univ.filter fun t : Fin 1 => t.1 < 0) = ∅ := by ext t; simp
      have hcond_k0 : clearB_valid act v_start o_c E_B (fun _ : Fin 1 => o_c) (fun _ => emb E'_B) :=
        ⟨fun a b _ => Fin.ext (by omega), fun _ => ho_mem, rfl, fun _ h => by omega,
          by change E'_B.1 ≤ _; rw [hfilt, Finset.sum_empty, add_zero]; have h1 : E'_B.1 < E_B o_c + E_B v_start + 1 := hB0_eq ▸ E'_B.2; omega⟩
      rw [if_pos hcond_k0]
      have hemb : (emb E'_B).1 = E'_B.1 := rfl
      dsimp only [clearB_evalAux, clearB_stepW]
      simp only [ite_true, mul_zero, add_zero, hemb]
      by_cases hstep_c : ((E'_B.1 : ℤ) ≤ (E_B o_c : ℤ) + (E_B v_start : ℤ)) ∧ E'_B.1 % 2 = (E_B o_c + E_B v_start) % 2
      · rw [if_pos hstep_c, Finset.mul_sum]; refine Finset.sum_congr rfl fun F_o _ => ?_
        rw [dif_pos ⟨hv, ho, hne, trivial⟩, if_pos hstep_c]
        by_cases htp : twinParity F_o
        · rw [if_pos htp, if_pos htp, mul_assoc]; congr 1; congr 1
          unfold clearB_pfaff_after
          refine Finset.prod_congr rfl fun sp' _ => ?_
          congr 1; unfold cauchyVerts; congr 1; funext w
          by_cases hwo : w = o_c
          · simp [hwo]
          · by_cases hwv : w = v_start
            · simp [hwv, hne]
            · simp [hwo, hwv]
        · rw [if_neg htp, if_neg htp, mul_zero]
      · rw [if_neg hstep_c]
        refine Finset.sum_eq_zero fun F_o _ => ?_
        rw [dif_pos ⟨hv, ho, hne, trivial⟩, if_neg hstep_c]; split_ifs <;> simp
    · intro e _ hnot
      have hgt : E_B o_c + E_B v_start < e.1 := by
        by_contra hle; apply hnot
        exact Finset.mem_map.mpr ⟨⟨e.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hfilt : (Finset.univ.filter fun t : Fin 1 => t.1 < 0) = ∅ := by ext t; simp
      rw [if_neg]; rintro ⟨_, _, _, _, hle⟩
      dsimp only at hle; rw [hfilt, Finset.sum_empty, add_zero] at hle; omega
  · intro a _ ha
    refine Finset.sum_eq_zero fun eSeq _ => ?_
    rw [if_neg]; rintro ⟨_, _, heq, _, _⟩; exact ha heq
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma clearB_sum_e0 (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S)
    (act : Finset (Fin S)) (v_start u : Fin S)
    (hv : v_start ∈ act) (ho : o_c ∈ act) (hne : v_start ≠ o_c)
    (hu_mem : u ∈ (act.erase v_start).erase o_c)
    (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ w : Fin S, StrictPartPow (2 * R') (E_B w)) :
    let E_tot : ℕ := ∑ w ∈ act, E_B w
    (∑ E'_B : Fin (Int.toNat (((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) + 1),
      if (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1) ∧
          E'_B.1 % 2 = (E_B u + E_B v_start) % 2 then
        clearB_wStep p K S ζ hζ act v_start o_c hv ho hne u
          (((E'_B.1 : ℤ) - ((E_B u : ℤ) + (E_B v_start : ℤ))) / 2) *
        (∑ F_1 : StrictPartPow (2 * R') E'_B.1,
          if twinParity F_1 then
            (∏ sp' : Fin (2 * R'),
              (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_1.1 sp', (2 * i + 1))
                (∑ i ∈ (I_B v_start).1 sp', (2 * i + 1))
                (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v_start).1 sp', rfl⟩ ⟨F_1.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                    else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                  (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                    else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                    else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
          else 0)
      else 0) =
    ∑ e0 : Fin (E_tot + 1),
      ∑ F_1 : StrictPartPow (2 * R') e0.1,
        if twinParity F_1 then
          clearB_stepW p K S ζ hζ act v_start o_c hv ho hne u R'
            (E_B v_start) (E_B u) e0.1 (I_B v_start) (I_B u) F_1 *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                  else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                  else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                  else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
        else 0 := by
  intro E_tot
  have hu_neo : u ≠ o_c := (Finset.mem_erase.mp hu_mem).1
  have hu_act' : u ∈ act.erase v_start := (Finset.mem_erase.mp hu_mem).2
  have hB_le : Int.toNat (((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) ≤ E_tot := by
    have h1 := Finset.add_sum_erase act E_B hv
    have h2 := Finset.add_sum_erase (act.erase v_start) E_B hu_act'
    rw [if_neg hu_neo]; dsimp only [E_tot]; omega
  let emb0 : Fin (Int.toNat (((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) + 1) ↪ Fin (E_tot + 1) :=
    ⟨fun e => ⟨e.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb0))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun E'_B _ => ?_
    have hemb0 : (emb0 E'_B).1 = E'_B.1 := rfl
    dsimp only [clearB_stepW]
    simp only [hemb0]
    by_cases hcond : ((E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) ∧
        E'_B.1 % 2 = (E_B u + E_B v_start) % 2
    · rw [if_pos hcond, Finset.mul_sum]; refine Finset.sum_congr rfl fun F_1 _ => ?_
      rw [if_pos hcond]
      by_cases htp : twinParity F_1
      · rw [if_pos htp, if_pos htp, mul_assoc]
      · rw [if_neg htp, if_neg htp, mul_zero]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun F_1 _ => ?_
      rw [if_neg hcond]; split_ifs <;> simp
  · intro e0 _ hnot
    have hgt : Int.toNat (((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) < e0.1 := by
      by_contra hle; apply hnot
      exact Finset.mem_map.mpr ⟨⟨e0.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    refine Finset.sum_eq_zero fun F_1 _ => ?_
    by_cases htp : twinParity F_1
    · rw [if_pos htp]; dsimp only [clearB_stepW]
      rw [if_neg (by rintro ⟨hle, _⟩; rw [if_neg hu_neo] at hle hgt; omega), zero_mul]
    · rw [if_neg htp]

private lemma clearB_reindex_cons {S E_tot : ℕ} {K : Type} [Field K]
    (act : Finset (Fin S)) (v_start o_c : Fin S) (k' : Fin (S - 1))
    (F : (Fin (k'.1 + 2) → Fin S) → (Fin (k'.1 + 2) → Fin (E_tot + 1)) → K)
    (hvanish : ∀ (u : Fin S) (seq' : Fin (k'.1 + 1) → Fin S) (eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1)),
      u ∉ (act.erase v_start).erase o_c → F (Fin.cons (α := fun _ => Fin S) u seq') eSeq = 0) :
    (∑ u ∈ (act.erase v_start).erase o_c,
      ∑ seq' : Fin (k'.1 + 1) → Fin S,
        ∑ e0 : Fin (E_tot + 1),
          ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
            F (Fin.cons (α := fun _ => Fin S) u seq') (Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq')) =
    ∑ seq : Fin (k'.1 + 2) → Fin S,
      ∑ eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1), F seq eSeq := by
  symm
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k'.1 + 2) => Fin S), Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ ((act.erase v_start).erase o_c))]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun seq' _ => ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k'.1 + 2) => Fin (E_tot + 1)), Fintype.sum_prod_type]
    rfl
  · intro u _ hnot
    refine Finset.sum_eq_zero fun seq' _ => Finset.sum_eq_zero fun eSeq _ => hvanish u seq' eSeq hnot

private lemma clearB_loop_ind (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ) (o_c : Fin S) :
    ∀ (n : ℕ) (act : Finset (Fin S)) (_hcard : act.card = n) (v_start : Fin S)
      (_hv : v_start ∈ act) (_ho : o_c ∈ act) (_hne : v_start ≠ o_c)
      (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
      (∀ u : Fin S, u ∉ act → E_B u = 0) →
      (∀ u : Fin S, twinParity (I_B u)) →
      let E_tot : ℕ := ∑ u ∈ act, E_B u
      (∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry ζ)
          (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
            (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
      ∑ k : Fin S,
        ∑ seq : Fin (k.1 + 1) → Fin S,
          ∑ eSeq : Fin (k.1 + 1) → Fin (E_tot + 1),
            if clearB_valid act v_start o_c E_B seq eSeq then
              ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k.1, by omega⟩).1,
                if twinParity F_o then
                  clearB_evalAux p K S ζ hζ o_c (k.1 + 1) act v_start R' E_B seq (fun t => (eSeq t).1) I_B
                    ⟨F_o.1, by simp [F_o.2]⟩ *
                  clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
                else 0
            else 0 := by
  intro n
  induction n with
  | zero =>
    intro act hcard v_start hv
    rw [Finset.card_eq_zero] at hcard; subst hcard; simp at hv
  | succ n ih =>
    intro act hcard v_start hv ho hne R' E_B I_B hsupp htwin E_tot
    have hS_pos : 0 < S := Fin.pos v_start
    rw [clearB_one_step p K S ζ hζ act v_start o_c hv ho hne R' E_B I_B hsupp htwin]
    have ho_mem : o_c ∈ act.erase v_start := Finset.mem_erase.mpr ⟨hne.symm, ho⟩
    rw [← Finset.add_sum_erase _ _ ho_mem]
    have hS_eq : S = (S - 1) + 1 := by omega
    have hRHS_split : ∀ (f : Fin S → K),
        (∑ k : Fin S, f k) =
        f ⟨0, hS_pos⟩ + ∑ k' : Fin (S - 1), f ⟨k'.1 + 1, by omega⟩ := fun f => by
      have h1 : (∑ k : Fin S, f k) = ∑ k : Fin ((S - 1) + 1), f (Fin.cast hS_eq.symm k) :=
        Finset.sum_equiv (Fin.castOrderIso hS_eq).toEquiv (fun _ => by simp) fun i _ => rfl
      rw [h1, Fin.sum_univ_succ]; congr 1
    rw [hRHS_split]; congr 1
    · exact clearB_k0_case p K S ζ hζ o_c act v_start hv ho hne R' E_B I_B
    · have hcard' : (act.erase v_start).card = n := by
        have := Finset.card_erase_of_mem hv; omega
      have hLHS_ih : ∀ u ∈ (act.erase v_start).erase o_c,
          (∑ E'_B : Fin (Int.toNat (((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1)) + 1),
            if (E'_B.1 : ℤ) ≤ ((E_B u : ℤ) + (E_B v_start : ℤ)) + 2 * (if u = o_c then 0 else -1) ∧
               E'_B.1 % 2 = (E_B u + E_B v_start) % 2 then
              clearB_wStep p K S ζ hζ act v_start o_c hv ho hne u
                (((E'_B.1 : ℤ) - ((E_B u : ℤ) + (E_B v_start : ℤ))) / 2) *
              (∑ F_1 : StrictPartPow (2 * R') E'_B.1,
                if twinParity F_1 then
                  (∏ sp' : Fin (2 * R'),
                    (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_1.1 sp', (2 * i + 1))
                      (∑ i ∈ (I_B v_start).1 sp', (2 * i + 1))
                      (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                      ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v_start).1 sp', rfl⟩ ⟨F_1.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'),
                    pfaffianList (cauchyPairEntry ζ)
                      (cauchyVerts
                        (m := fun x => if x = u then ∑ i ∈ F_1.1 sp', (2 * i + 1)
                          else if x = v_start then 0 else ∑ i ∈ (I_B x).1 sp', (2 * i + 1))
                        (fun x => if hx : x = u then ⟨F_1.1 sp', by simp [hx]⟩
                          else if hv' : x = v_start then ⟨∅, by rw [if_neg hx, if_pos hv']; simp⟩
                          else ⟨(I_B x).1 sp', by simp [hx, hv']⟩)))
                else 0)
            else 0) =
          ∑ k' : Fin (S - 1),
            ∑ seq' : Fin (k'.1 + 1) → Fin S,
              ∑ e0 : Fin (E_tot + 1),
                ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
                  let seq : Fin (k'.1 + 2) → Fin S := Fin.cons (α := fun _ => Fin S) u seq'
                  let eSeq : Fin (k'.1 + 2) → Fin (E_tot + 1) := Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq'
                  if clearB_valid act v_start o_c E_B seq eSeq then
                    ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
                      if twinParity F_o then
                        clearB_evalAux p K S ζ hζ o_c (k'.1 + 2) act v_start R' E_B seq (fun t => (eSeq t).1) I_B
                          ⟨F_o.1, by simp [F_o.2]⟩ *
                        clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
                      else 0
                  else 0 := by
        intro u hu_mem
        have hu_neo : u ≠ o_c := (Finset.mem_erase.mp hu_mem).1
        have hu_act' : u ∈ act.erase v_start := (Finset.mem_erase.mp hu_mem).2
        rw [clearB_sum_e0 p K S ζ hζ o_c act v_start u hv ho hne hu_mem R' E_B I_B]
        trans ∑ e0 : Fin (E_tot + 1),
            ∑ k' : Fin (S - 1), ∑ seq' : Fin (k'.1 + 1) → Fin S, ∑ eSeq' : Fin (k'.1 + 1) → Fin (E_tot + 1),
              let seq := Fin.cons (α := fun _ => Fin S) u seq'
              let eSeq := Fin.cons (α := fun _ => Fin (E_tot + 1)) e0 eSeq'
              if clearB_valid act v_start o_c E_B seq eSeq then
                ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
                  if twinParity F_o then
                    clearB_evalAux p K S ζ hζ o_c (k'.1 + 2) act v_start R' E_B seq (fun t => (eSeq t).1) I_B
                      ⟨F_o.1, by simp [F_o.2]⟩ *
                    clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
                  else 0
              else 0
        · refine Finset.sum_congr rfl fun e0 _ =>
            clearB_step_expand p K S ζ hζ o_c act v_start u hv ho hne hu_mem R' E_B I_B hsupp htwin
              (fun E'_fn I'_B hs ht => ih (act.erase v_start) hcard' u hu_act' ho_mem hu_neo R' E'_fn I'_B hs ht) e0
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl hLHS_ih]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
      exact clearB_reindex_cons act v_start o_c k'
        (fun seq eSeq =>
          if clearB_valid act v_start o_c E_B seq eSeq then
            ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k'.1 + 1, by omega⟩).1,
              if twinParity F_o then
                clearB_evalAux p K S ζ hζ o_c (k'.1 + 2) act v_start R' E_B seq (fun t => (eSeq t).1) I_B
                  ⟨F_o.1, by simp [F_o.2]⟩ *
                clearB_pfaff_after ζ R' o_c v_start E_B I_B seq F_o
              else 0
          else 0)
        (fun u seq' eSeq hnot => by
          rw [if_neg]; rintro ⟨_, hmem, _, hno, _⟩
          exact hnot (Finset.mem_erase.mpr ⟨hno 0 (by dsimp; omega), hmem 0⟩))

private lemma part6c_clearB_loop :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
       (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
       (activeB : Finset (Fin S)) (v_start o_c : Fin S)
       (_hv : v_start ∈ activeB) (_ho : o_c ∈ activeB) (_hne : v_start ≠ o_c),
       ∃ (clearEval :
           ∀ (R' : ℕ) (E_B : Fin S → ℕ)
             (k : ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ),
             (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
             StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0) → K),
         (∀ R' E_B k seq eSeq I₁ I₂ F_o,
           (∀ u, (u = v_start ∨ u = o_c ∨ ∃ t : Fin k, t.1 + 1 < k ∧ seq t = u) → I₁ u = I₂ u) →
           clearEval R' E_B k seq eSeq I₁ F_o = clearEval R' E_B k seq eSeq I₂ F_o) ∧
         ∀ (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
           (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
           (∀ (u : Fin S) (r : Fin R'),
             (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
             (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
           let E_tot : ℕ := ∑ u ∈ activeB, E_B u
           (∏ sp' : Fin (2 * R'),
             pfaffianList (cauchyPairEntry ζ)
               (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                 (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
           ∑ k : Fin S,
             ∑ seq : Fin (k.1 + 1) → Fin S,
               ∑ eSeq : Fin (k.1 + 1) → Fin (E_tot + 1),
                 if (Function.Injective seq ∧
                     (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase v_start) ∧
                     seq ⟨k.1, by omega⟩ = o_c ∧
                     (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
                     (eSeq ⟨k.1, by omega⟩).1 ≤
                       E_B o_c + E_B v_start +
                         ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t)) then
                   ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k.1, by omega⟩).1,
                     if ∀ r : Fin R',
                         (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                         (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                       clearEval R' E_B (k.1 + 1) seq (fun t => (eSeq t).1) I_B
                         ⟨F_o.1, by simp [F_o.2]⟩ *
                       (∏ sp' : Fin (2 * R'),
                         pfaffianList (cauchyPairEntry ζ)
                           (cauchyVerts
                             (m := fun w =>
                               if w = o_c then ∑ i ∈ F_o.1 sp', (2 * i + 1)
                               else if w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then 0
                               else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                             (fun w =>
                               if ho' : w = o_c then ⟨F_o.1 sp', by simp [ho']⟩
                               else if hcl : w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then
                                 ⟨∅, by rw [if_neg ho', if_pos hcl]; simp⟩
                               else ⟨(I_B w).1 sp', by simp [ho', hcl]⟩)))
                     else 0
                 else 0 := by
  intro p _ K _ _ S ζ hζ activeB v_start o_c hv ho hne
  refine ⟨fun R' E_B k seq eSeq I_B F_o => clearB_evalAux p K S ζ hζ o_c k activeB v_start R' E_B seq eSeq I_B F_o,
    fun R' E_B k seq eSeq I₁ I₂ F_o h => clearB_evalAux_congr p K S ζ hζ o_c k activeB v_start R' E_B seq eSeq I₁ I₂ F_o h, ?_⟩
  intro R' E_B I_B hsupp htwin E_tot
  rw [clearB_loop_ind p K S ζ hζ o_c activeB.card activeB rfl v_start hv ho hne R' E_B I_B hsupp htwin]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun seq _ => Finset.sum_congr rfl fun eSeq _ => ?_
  dsimp only [clearB_valid]
  by_cases hvld : Function.Injective seq ∧ (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase v_start) ∧
      seq ⟨k.1, by omega⟩ = o_c ∧ (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
      (eSeq ⟨k.1, by omega⟩).1 ≤ E_B o_c + E_B v_start + ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t)
  · rw [if_pos hvld, if_pos hvld]
    refine Finset.sum_congr rfl fun F_o _ => ?_
    by_cases htp : twinParity F_o
    · have htp' : ∀ r : Fin R',
          (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := htp
      rw [if_pos htp, if_pos htp']; rfl
    · have htp' : ¬ ∀ r : Fin R',
          (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := htp
      rw [if_neg htp, if_neg htp']
  · rw [if_neg hvld, if_neg hvld]

end SimpleOmega94.LocalConcStep6

theorem solution :
    -- (6a) Bulk + remainder factorization of a canonically bundled input network into local `L_h`
    (∀ (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g)
        (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ SimpleOmega94.StrictPart (hOfQ q)),
      let s_cell : ℕ := 1 + 100 * D + g
      ∃ (locQ :
            Fin numCols → (Fin numCols → Bool) →
            (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
            (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) →
            Fin s_cell → ℕ)
        (locNbrCol :
            Fin numCols → (Fin numCols → Bool) → Fin g → Option (Fin numCols))
        (locForm :
            ∀ (K : Type) [Field K]
              (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
              (vPres : Fin (100 * D) → Bool) (vAnc : Fin (100 * D) → Bool)
              (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
              (∀ s : Fin s_cell,
                SimpleOmega94.StrictPart (hOfQ (locQ myCol nbrPres vPres vAnc Q_loc s))) → K)
        (locVertBulk :
            ∀ (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
              (myBW : Fin numCols → Fin (100 * D) → ℕ),
              ((Fin myDeg → Bool) → K) →
              (Fin myExtDeg → Bool) →
              (Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool) →
              (Fin R → SimpleOmega94.StrictPart (hOfQ (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R))) → K),
        (∀ myCol nbrPres vPres vAnc Q_loc,
          (∀ r₁ r₂ : Fin g, locNbrCol myCol nbrPres r₁ = locNbrCol myCol nbrPres r₂ →
            locNbrCol myCol nbrPres r₁ ≠ none → r₁ = r₂) ∧
          (∀ r : Fin g, ∀ c', locNbrCol myCol nbrPres r = some c' →
            c' ≠ myCol ∧ nbrPres c' = true) ∧
          ((Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
            ∀ c' : Fin numCols, c' ≠ myCol → nbrPres c' = true →
              ∃ r : Fin g, locNbrCol myCol nbrPres r = some c') ∧
          (∀ r : Fin g, locNbrCol myCol nbrPres r = none →
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ = 0) ∧
          (∀ r : Fin g, ∀ c', locNbrCol myCol nbrPres r = some c' →
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ =
              ∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
                if vPres i = true then Q_loc i c' j else 0) ∧
          (∀ i : Fin (100 * D),
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + i.1, by omega⟩ =
              if vPres i = true ∧ vAnc i = false then
                ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i c' j
              else 0)) ∧
        ∀ (K : Type) [Field K] (R numHost nExt : ℕ), 1 ≤ R →
          ∀ (adj : Fin numHost → Fin numHost → Bool),
            (∀ u v, adj u v = adj v u) →
            (∀ u, adj u u = false) →
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
            ∀ (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v →
                (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
              ∀ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (_hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin (100 * D))
                (isAnchor : Fin numVerts → Bool)
                (extDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ),
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) →
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) →
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) →
                (∀ v, isAnchor v = false → extDeg v = 0) →
                (∀ u v, inBundleW u v = inBundleW v u) →
                (∀ u, inBundleW u u = 0) →
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) →
                (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) →
                (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) →
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = extDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                        (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = extDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                        (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) →
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) →
                let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
                  @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
                let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
                let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
                  match vertAt h i with | none => false | some v => isAnchor v
                let bwLoc (v : Fin numVerts) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
                  match nbrOf (hostOf v) c with
                  | some h' => match vertAt h' j with
                    | some u => inBundleW v u
                    | none => 0
                  | none => 0
                let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c : Fin numCols)
                    (j : Fin (100 * D)) : ℕ :=
                  match vertAt h i with
                  | some v => bwLoc v c j / R
                  | none => 0
                let qV (v : Fin numVerts) : ℕ :=
                  ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j / R
                let remV (v : Fin numVerts) : ℕ :=
                  ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j % R
                let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
                let qSeam (e : SeamIdx) : ℕ :=
                  ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
                    ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
                      inBundleW v u / R
                let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
                  Fin (inBundleW p.1.1 p.1.2 % R)
                ∃ (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
                  (vRemEdge : ∀ v : Fin numVerts, Fin (remV v) → RemIdx)
                  (cellTuple :
                    (∀ e : SeamIdx, Fin R → SimpleOmega94.StrictPart (hOfQ (qSeam e))) →
                    (∀ v : Fin numVerts, Fin R → SimpleOmega94.StrictPart (hOfQ (qV v))) →
                    ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin s_cell),
                      SimpleOmega94.StrictPart (hOfQ (locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s))),
                  (∀ h : Fin numHost,
                    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = true →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = qV v) ∧
                    ((∀ v : Fin numVerts, hostOf v = h → isAnchor v = false) →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = 0) ∧
                    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = false →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + (locIdx v).1, by omega⟩ = qV v) ∧
                    (∀ e : SeamIdx, ∀ r : Fin g,
                      ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
                       (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + 100 * D + r.1, by omega⟩ = qSeam e)) ∧
                  (∀ I_seam I_vert h sp,
                    (∀ v, hostOf v = h → isAnchor v = true →
                      (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (I_vert v sp).1) ∧
                    ((∀ v, hostOf v = h → isAnchor v = false) →
                      (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
                    (∀ i : Fin (100 * D),
                      (∀ v, hostOf v = h → locIdx v = i → isAnchor v = false →
                        (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (I_vert v sp).1) ∧
                      ((∀ v, hostOf v = h → locIdx v = i → isAnchor v = true) →
                        (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1)) ∧
                    (∀ r : Fin g,
                      (locNbrCol (col h) (nbrPres h) r = none →
                        (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
                      (∀ e : SeamIdx,
                        ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
                         (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
                        (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (I_seam e sp).1))) ∧
                  (∀ v (p : Fin (deg v)) (hp : p.1 < extDeg v),
                    wire v p = Sum.inr (vExtBit v ⟨p.1, hp⟩)) ∧
                  (∀ v (q : Fin (remV v)),
                    (vRemEdge v q).1.1.1 = v ∨ (vRemEdge v q).1.1.2 = v) ∧
                  (∀ v : Fin numVerts, qV v = ∑ u : Fin numVerts, inBundleW v u / R) ∧
                  (∀ v : Fin numVerts, remV v = ∑ u : Fin numVerts, inBundleW v u % R) ∧
                  (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
                    let 𝒩 : SimpleOmega94.TensorNet K nExt :=
                      { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
                        wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
                        table := tables }
                    𝒩.eval x =
                      ∑ assignRem : RemIdx → Bool,
                        ∑ I_seam : ∀ e : SeamIdx, Fin R → SimpleOmega94.StrictPart (hOfQ (qSeam e)),
                          ∑ I_vert : ∀ v : Fin numVerts, Fin R → SimpleOmega94.StrictPart (hOfQ (qV v)),
                            (∏ v : Fin numVerts,
                              locVertBulk K R (deg v) (extDeg v) (bwLoc v) (tables v)
                                (fun p => x (vExtBit v p))
                                (fun q => assignRem (vRemEdge v q))
                                (I_vert v)) *
                            (∏ h : Fin numHost,
                              ∏ sp : Fin R,
                                locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
                                  (cellTuple I_seam I_vert h sp)))) ∧
    -- (6b) Generic `Fintype` binary codec + prefix-free Elias-gamma `(T, numCols)` header codec
    ((∀ {α : Type} [Fintype α] {L : ℕ}, Fintype.card α ≤ 2 ^ L →
        ∃ (enc : α → (Fin L → Bool)) (dec : (Fin L → Bool) → Option α),
          (∀ a, dec (enc a) = some a) ∧
          (∀ bits a, dec bits = some a → bits = enc a)) ∧
     (∀ (C_D : ℕ), 1 ≤ C_D →
        ∃ (packHdr : ℕ → ℕ → List Bool → List Bool)
          (unpackHdr : List Bool → Option (ℕ × ℕ × List Bool)),
          (∀ T numCols payload, numCols ≤ C_D →
            unpackHdr (packHdr T numCols payload) = some (T, numCols, payload)) ∧
          (∀ T numCols payload, numCols ≤ C_D →
            (packHdr T numCols payload).length ≤
              2 * (Nat.log 2 T + 1) + (Nat.log 2 C_D + 1) + payload.length + 2))) ∧
    -- (6c) Pure Sphere-B seam-clearance loop (`R = 0, seams = ∅, L_cut = 1`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
       (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
       (activeB : Finset (Fin S)) (v_start o_c : Fin S)
       (_hv : v_start ∈ activeB) (_ho : o_c ∈ activeB) (_hne : v_start ≠ o_c),
       ∃ (clearEval :
           ∀ (R' : ℕ) (E_B : Fin S → ℕ)
             (k : ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ),
             (∀ u : Fin S, SimpleOmega94.StrictPartPow (2 * R') (E_B u)) →
             SimpleOmega94.StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0) → K),
         (∀ R' E_B k seq eSeq I₁ I₂ F_o,
           (∀ u, (u = v_start ∨ u = o_c ∨ ∃ t : Fin k, t.1 + 1 < k ∧ seq t = u) → I₁ u = I₂ u) →
           clearEval R' E_B k seq eSeq I₁ F_o = clearEval R' E_B k seq eSeq I₂ F_o) ∧
         ∀ (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, SimpleOmega94.StrictPartPow (2 * R') (E_B u)),
           (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
           (∀ (u : Fin S) (r : Fin R'),
             (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
             (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
           let E_tot : ℕ := ∑ u ∈ activeB, E_B u
           (∏ sp' : Fin (2 * R'),
             SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
               (SimpleOmega94.cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                 (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
           ∑ k : Fin S,
             ∑ seq : Fin (k.1 + 1) → Fin S,
               ∑ eSeq : Fin (k.1 + 1) → Fin (E_tot + 1),
                 if (Function.Injective seq ∧
                     (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase v_start) ∧
                     seq ⟨k.1, by omega⟩ = o_c ∧
                     (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
                     (eSeq ⟨k.1, by omega⟩).1 ≤
                       E_B o_c + E_B v_start +
                         ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t)) then
                   ∑ F_o : SimpleOmega94.StrictPartPow (2 * R') (eSeq ⟨k.1, by omega⟩).1,
                     if ∀ r : Fin R',
                         (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                         (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                       clearEval R' E_B (k.1 + 1) seq (fun t => (eSeq t).1) I_B
                         ⟨F_o.1, by simp [F_o.2]⟩ *
                       (∏ sp' : Fin (2 * R'),
                         SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
                           (SimpleOmega94.cauchyVerts
                             (m := fun w =>
                               if w = o_c then ∑ i ∈ F_o.1 sp', (2 * i + 1)
                               else if w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then 0
                               else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                             (fun w =>
                               if ho' : w = o_c then ⟨F_o.1 sp', by simp [ho']⟩
                               else if hcl : w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then
                                 ⟨∅, by rw [if_neg ho', if_pos hcl]; simp⟩
                               else ⟨(I_B w).1 sp', by simp [ho', hcl]⟩)))
                     else 0
                 else 0) := by
  refine ⟨?_, SimpleOmega94.LocalConcStep6.part6b_codecs, SimpleOmega94.LocalConcStep6.part6c_clearB_loop⟩
  intro D g numCols hD hg hOfQ encOfQ
  refine ⟨SimpleOmega94.LocalConcStep6.part6a_locQ D g numCols,
    SimpleOmega94.LocalConcStep6.part6a_locNbrCol g numCols,
    SimpleOmega94.LocalConcStep6.part6a_locForm D g numCols hD hOfQ encOfQ,
    SimpleOmega94.LocalConcStep6.part6a_locVertBulk D numCols hD hOfQ encOfQ,
    fun myCol nbrPres vPres vAnc Q_loc =>
      SimpleOmega94.LocalConcStep6.part6a_local_props D g numCols hD hg myCol nbrPres vPres vAnc Q_loc,
    fun K _ R numHost nExt hR adj hs hi hd col hc nv ne deg w hI hIP hE ho li ia ed bw hlj hea hau hne hbs hbi hba hdg hei hca hwa =>
      SimpleOmega94.LocalConcStep6.part6a_global_factorization D g numCols hD hg hOfQ encOfQ K R numHost nExt hR
        adj hs hi hd col hc nv ne deg w hI hIP hE ho li ia ed bw hlj hea hau hne hbs hbi hba hdg hei hca hwa⟩
