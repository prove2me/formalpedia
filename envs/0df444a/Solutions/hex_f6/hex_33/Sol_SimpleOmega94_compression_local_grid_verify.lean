-- Prove2me | solution 1 for SimpleOmega94.compression_local_grid_verify
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T05:18:08.431699+00:00
-- url     : https://prove2.me/submissions/d7c134cf-74c7-4523-bd8a-d6a3cc5265fd

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_06.hex_0b.Thm_SimpleOmega94_compression_batched_verify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalGridVerify

/-! ## Section 1: Core Constants, Primitive Networks & Wiring Helpers -/

private noncomputable def cBv : ℕ := Classical.choose SimpleOmega94.compression_batched_verify
private noncomputable def cLgv : ℕ := 60 * cBv + 60

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin d =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hv ⊢
      exact Sigma.ext (Fin.ext (by dsimp only; omega)) (heq_of_eq hv)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ => f

private lemma apply3_congr {α β γ δ : Type*} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by subst ha; subst hb; subst hc; rfl

private lemma apply4_congr {α β γ δ ε : Type*} (f : α → β → γ → δ → ε)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    f a₁ b₁ c₁ d₁ = f a₂ b₂ c₂ d₂ := by subst ha; subst hb; subst hc; subst hd; rfl

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet; simp

private lemma singleVertNet_triv {K : Type} [Field K] (d : ℕ) (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma singleVertNet_size {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    (singleVertNet d f).size = 1 + d := by
  unfold TensorNet.size singleVertNet; simp

private def constTrivNet {K : Type} [Field K] (totIn : ℕ) (val : K) : TensorNet K totIn where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => 0
  wire := fun _ p => p.elim0
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun e => by
    have h0 : (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin 0 => (vp.2.elim0 : Fin 0 ⊕ Fin totIn) = Sum.inr e) = ∅ := by
      ext ⟨_, p⟩; exact p.elim0
    rw [h0]; simp
  table := fun _ _ => val

private lemma constTrivNet_triv {K : Type} [Field K] (totIn : ℕ) (val : K) :
    ∀ v : Fin (constTrivNet totIn val).numVerts, (constTrivNet totIn val).deg v ≤ 3 := fun _ => by
  dsimp only [constTrivNet]; omega

private lemma constTrivNet_eval {K : Type} [Field K] (totIn : ℕ) (val : K)
    (x : Fin totIn → Bool) : (constTrivNet totIn val).eval x = val := by
  unfold TensorNet.eval constTrivNet; simp

private lemma constTrivNet_size {K : Type} [Field K] (totIn : ℕ) (val : K) :
    (constTrivNet totIn val).size = 1 + totIn := by
  unfold TensorNet.size constTrivNet; simp

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [DecidableEq IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x = ∑ assign : IntVar → Bool,
          ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  obtain ⟨N, hDeg, hEval, hSize⟩ := SimpleOmega94.compression_prep.2.2.1 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  refine ⟨N, fun v => (hDeg v).resolve_right (fun ⟨r, _⟩ => r.elim0), ?_, ?_⟩
  · intro x; rw [hEval x]
    exact congrArg₂ (@Finset.sum (IntVar → Bool) K _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) rfl
  · refine le_trans hSize ?_
    dsimp only
    have hsum : (∑ m : Mod, ((net m).numVerts + (net m).numIntEdges + 3 * arity m)) ≤
        ∑ m : Mod, 3 * (net m).size :=
      Finset.sum_le_sum fun m _ => by dsimp only [TensorNet.size]; omega
    omega

private lemma prod_fin_mul_eq {K : Type} [CommMonoid K] (a b : ℕ) (f : Fin a → Fin b → K) :
    (∏ idx : Fin (a * b),
      let i : Fin a := ⟨idx.1 / b, Nat.div_lt_of_lt_mul (mul_comm a b ▸ idx.2)⟩
      let j : Fin b := ⟨idx.1 % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hb0 =>
        Nat.not_lt_zero _ (lt_of_lt_of_eq idx.2 (by rw [hb0, mul_zero])))⟩
      f i j) = ∏ i : Fin a, ∏ j : Fin b, f i j := by
  by_cases hb : b = 0
  · subst hb
    have h1 : (Finset.univ : Finset (Fin (a * 0))) = ∅ := by
      ext x; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      exact fun _ => Nat.not_lt_zero _ (lt_of_lt_of_eq x.2 (mul_zero a))
    rw [h1, Finset.prod_empty]; simp
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    rw [← Fintype.prod_prod_type']
    let e : Fin a × Fin b ≃ Fin (a * b) :=
      { toFun := fun p => ⟨p.1.1 * b + p.2.1, by
          have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt p.1.2)
          rw [Nat.succ_mul] at h1; omega⟩
        invFun := fun idx => (⟨idx.1 / b, Nat.div_lt_of_lt_mul (mul_comm a b ▸ idx.2)⟩,
          ⟨idx.1 % b, Nat.mod_lt _ hbpos⟩)
        left_inv := fun ⟨i, j⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · dsimp only; rw [mul_comm i.1 b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.2, add_zero]
          · dsimp only; rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx => Fin.ext (by
          dsimp only; rw [mul_comm (idx.1 / b) b]; exact Nat.div_add_mod idx.1 b) }
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
    have hd : (e (i, j)).1 / b = i.1 := by
      change (i.1 * b + j.1) / b = i.1
      rw [mul_comm i.1 b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.2, add_zero]
    have hm : (e (i, j)).1 % b = j.1 := by
      change (i.1 * b + j.1) % b = j.1
      rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    exact congrArg₂ f (Fin.ext hd) (Fin.ext hm)

/-! ## Section 2: Bit-Pack/Unpack Helpers for Local Checkers -/

private def packInit (W_in W_wit W_st : ℕ)
    (a : Fin W_in → Bool) (w : Fin W_wit → Bool) (s : Fin W_st → Bool) :
    Fin (W_in + W_wit + W_st) → Bool := fun q =>
  if h1 : q.1 < W_in then a ⟨q.1, h1⟩
  else if h2 : q.1 < W_in + W_wit then w ⟨q.1 - W_in, by omega⟩
  else s ⟨q.1 - W_in - W_wit, by omega⟩

private def unpackInitIn (W_in W_wit W_st : ℕ) (z : Fin (W_in + W_wit + W_st) → Bool) : Fin W_in → Bool :=
  fun b => z ⟨b.1, by omega⟩

private def unpackInitWit (W_in W_wit W_st : ℕ) (z : Fin (W_in + W_wit + W_st) → Bool) : Fin W_wit → Bool :=
  fun b => z ⟨W_in + b.1, by omega⟩

private def unpackInitSt (W_in W_wit W_st : ℕ) (z : Fin (W_in + W_wit + W_st) → Bool) : Fin W_st → Bool :=
  fun b => z ⟨W_in + W_wit + b.1, by omega⟩

private lemma unpack_packInit (W_in W_wit W_st : ℕ)
    (a : Fin W_in → Bool) (w : Fin W_wit → Bool) (s : Fin W_st → Bool) :
    unpackInitIn W_in W_wit W_st (packInit W_in W_wit W_st a w s) = a ∧
    unpackInitWit W_in W_wit W_st (packInit W_in W_wit W_st a w s) = w ∧
    unpackInitSt W_in W_wit W_st (packInit W_in W_wit W_st a w s) = s := by
  refine ⟨funext fun b => ?_, funext fun b => ?_, funext fun b => ?_⟩
  · dsimp only [unpackInitIn, packInit]; rw [dif_pos b.2]
  · dsimp only [unpackInitWit, packInit]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · dsimp only [unpackInitSt, packInit]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)

private def packStep (D_nbr W_st : ℕ)
    (sCur : Fin W_st → Bool) (act : Fin D_nbr → Bool)
    (recv : Fin D_nbr → Fin W_st → Bool) (sNxt : Fin W_st → Bool) :
    Fin (W_st + D_nbr + D_nbr * W_st + W_st) → Bool := fun q =>
  if h1 : q.1 < W_st then sCur ⟨q.1, h1⟩
  else if h2 : q.1 < W_st + D_nbr then act ⟨q.1 - W_st, by omega⟩
  else if h3 : q.1 < W_st + D_nbr + D_nbr * W_st then
    let rem := q.1 - W_st - D_nbr
    have hrem : rem < D_nbr * W_st := by omega
    have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hrem; exact Nat.not_lt_zero _ hrem
    recv ⟨rem / W_st, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem)⟩
      ⟨rem % W_st, Nat.mod_lt _ hWpos⟩
  else sNxt ⟨q.1 - W_st - D_nbr - D_nbr * W_st, by omega⟩

private def unpackStepCur (D_nbr W_st : ℕ)
    (z : Fin (W_st + D_nbr + D_nbr * W_st + W_st) → Bool) : Fin W_st → Bool :=
  fun b => z ⟨b.1, by omega⟩

private def unpackStepAct (D_nbr W_st : ℕ)
    (z : Fin (W_st + D_nbr + D_nbr * W_st + W_st) → Bool) : Fin D_nbr → Bool :=
  fun d => z ⟨W_st + d.1, by omega⟩

private def unpackStepRecv (D_nbr W_st : ℕ)
    (z : Fin (W_st + D_nbr + D_nbr * W_st + W_st) → Bool) : Fin D_nbr → Fin W_st → Bool :=
  fun d b => z ⟨W_st + D_nbr + d.1 * W_st + b.1, by
    have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt d.2)
    rw [Nat.succ_mul] at h1; omega⟩

private def unpackStepNxt (D_nbr W_st : ℕ)
    (z : Fin (W_st + D_nbr + D_nbr * W_st + W_st) → Bool) : Fin W_st → Bool :=
  fun b => z ⟨W_st + D_nbr + D_nbr * W_st + b.1, by omega⟩

private lemma unpack_packStep (D_nbr W_st : ℕ)
    (sCur : Fin W_st → Bool) (act : Fin D_nbr → Bool)
    (recv : Fin D_nbr → Fin W_st → Bool) (sNxt : Fin W_st → Bool) :
    unpackStepCur D_nbr W_st (packStep D_nbr W_st sCur act recv sNxt) = sCur ∧
    unpackStepAct D_nbr W_st (packStep D_nbr W_st sCur act recv sNxt) = act ∧
    unpackStepRecv D_nbr W_st (packStep D_nbr W_st sCur act recv sNxt) = recv ∧
    unpackStepNxt D_nbr W_st (packStep D_nbr W_st sCur act recv sNxt) = sNxt := by
  refine ⟨funext fun b => ?_, funext fun d => ?_, funext fun d => funext fun b => ?_, funext fun b => ?_⟩
  · dsimp only [unpackStepCur, packStep]; rw [dif_pos b.2]
  · dsimp only [unpackStepAct, packStep]
    rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
  · dsimp only [unpackStepRecv, packStep]
    have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt d.2)
    rw [Nat.succ_mul] at h1
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hsub : W_st + D_nbr + d.1 * W_st + b.1 - W_st - D_nbr = d.1 * W_st + b.1 := by omega
    have hWpos : 0 < W_st := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
    have hdiv : (W_st + D_nbr + d.1 * W_st + b.1 - W_st - D_nbr) / W_st = d.1 := by
      rw [hsub, mul_comm d.1 W_st, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.2, add_zero]
    have hmod : (W_st + D_nbr + d.1 * W_st + b.1 - W_st - D_nbr) % W_st = b.1 := by
      rw [hsub, mul_comm d.1 W_st, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
    congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
  · dsimp only [unpackStepNxt, packStep]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)

private def packOut (W_st W_out : ℕ) (s : Fin W_st → Bool) (o : Fin W_out → Bool) :
    Fin (W_st + W_out) → Bool := fun q =>
  if h1 : q.1 < W_st then s ⟨q.1, h1⟩ else o ⟨q.1 - W_st, by omega⟩

private def unpackOutSt (W_st W_out : ℕ) (z : Fin (W_st + W_out) → Bool) : Fin W_st → Bool :=
  fun b => z ⟨b.1, by omega⟩

private def unpackOutArr (W_st W_out : ℕ) (z : Fin (W_st + W_out) → Bool) : Fin W_out → Bool :=
  fun b => z ⟨W_st + b.1, by omega⟩

private lemma unpack_packOut (W_st W_out : ℕ) (s : Fin W_st → Bool) (o : Fin W_out → Bool) :
    unpackOutSt W_st W_out (packOut W_st W_out s o) = s ∧
    unpackOutArr W_st W_out (packOut W_st W_out s o) = o := by
  refine ⟨funext fun b => ?_, funext fun b => ?_⟩
  · dsimp only [unpackOutSt, packOut]; rw [dif_pos b.2]
  · dsimp only [unpackOutArr, packOut]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

/-! ## Section 3: Sum-Collapse Lemma for Layer Routing & XOR Shift -/

private lemma grid_route_collapse {K : Type} [Field K]
    (H μ L D_nbr W_st : ℕ) (hL : 1 ≤ L)
    (actOut : Fin H → Fin D_nbr → Bool) (eidOut : Fin H → Fin D_nbr → ℕ)
    (actIn : Fin H → Fin D_nbr → Bool) (eidIn : Fin H → Fin D_nbr → ℕ)
    (shiftIn : Fin H → Fin D_nbr → Fin μ → Bool)
    (hOutInj : ∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
      eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂)
    (_hInInj : ∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
      eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rest : (Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool) → K) :
    (∑ rawRecv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool,
      ∑ recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool,
        rest recv *
        (∏ ℓ : Fin L,
          if (∀ h d, actOut h d = true →
                ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                  rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
             (∀ h' d', actIn h' d' = true →
                ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                  st ℓ.castSucc h = rawRecv ℓ h' d')
          then (1 : K) else 0) *
        (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
          if actIn h d = false → rawRecv ℓ h d z b = false then (1 : K) else 0) *
        (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
          if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
              recv ℓ h d z b =
                rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                  Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
          then (1 : K) else 0)) =
    if hTopo :
        (∀ h d, actOut h d = true →
          ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
        (∀ h' d', actIn h' d' = true →
          ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
      rest (fun ℓ h d z =>
        if ha : actIn h d = true then
          let hSrc := Classical.choose (hTopo.2 h d ha)
          let zShift : Fin (2 ^ μ) :=
            ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
          st ℓ.castSucc hSrc zShift
        else fun _ => false)
    else 0 := by
  by_cases hTopo :
      (∀ h d, actOut h d = true →
        ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
      (∀ h' d', actIn h' d' = true →
        ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d')
  · rw [dif_pos hTopo]
    let rawStar : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool :=
      fun ℓ h d z b =>
        if ha : actIn h d = true then st ℓ.castSucc (Classical.choose (hTopo.2 h d ha)) z b else false
    let recvStar : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool :=
      fun ℓ h d z b =>
        rawStar ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
          Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
    have hRecvEq : recvStar = (fun ℓ h d z =>
        if ha : actIn h d = true then
          let hSrc := Classical.choose (hTopo.2 h d ha)
          let zShift : Fin (2 ^ μ) :=
            ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
          st ℓ.castSucc hSrc zShift
        else fun _ => false) := by
      funext ℓ h d z b; dsimp only [recvStar, rawStar]; split_ifs <;> rfl
    rw [← hRecvEq]
    have hInner : ∀ rawRecv recv,
        rest recv *
        (∏ ℓ : Fin L,
          if (∀ h d, actOut h d = true →
                ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                  rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
             (∀ h' d', actIn h' d' = true →
                ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                  st ℓ.castSucc h = rawRecv ℓ h' d')
          then (1 : K) else 0) *
        (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
          if actIn h d = false → rawRecv ℓ h d z b = false then (1 : K) else 0) *
        (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
          if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
              recv ℓ h d z b =
                rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                  Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
          then (1 : K) else 0) =
        if rawRecv = rawStar ∧ recv = recvStar then rest recvStar else 0 := by
      intro rawRecv recv
      by_cases hEq : rawRecv = rawStar ∧ recv = recvStar
      · rw [if_pos hEq]; rcases hEq with ⟨rfl, rfl⟩
        have hP1 : (∏ ℓ : Fin L,
            if (∀ h d, actOut h d = true →
                  ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                    rawStar ℓ h' d' = st ℓ.castSucc h) ∧
               (∀ h' d', actIn h' d' = true →
                  ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                    st ℓ.castSucc h = rawStar ℓ h' d')
            then (1 : K) else 0) = 1 := by
          refine Finset.prod_eq_one fun ℓ _ => if_pos ⟨?_, ?_⟩
          · intro h d haO
            obtain ⟨h', d', haI, heid⟩ := hTopo.1 h d haO
            refine ⟨h', d', haI, heid, ?_⟩
            have hsp := Classical.choose_spec (Classical.choose_spec (hTopo.2 h' d' haI))
            have hsrcEq := (hOutInj _ _ h d hsp.1 haO (hsp.2.trans heid)).1
            funext z b; dsimp only [rawStar]; rw [dif_pos haI, hsrcEq]
          · intro h' d' haI
            let h := Classical.choose (hTopo.2 h' d' haI)
            let d := Classical.choose (Classical.choose_spec (hTopo.2 h' d' haI))
            have hsp := Classical.choose_spec (Classical.choose_spec (hTopo.2 h' d' haI))
            refine ⟨h, d, hsp.1, hsp.2, ?_⟩
            funext z b; dsimp only [rawStar]; rw [dif_pos haI]
        have hP2 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
            if actIn h d = false → rawStar ℓ h d z b = false then (1 : K) else 0) = 1 := by
          refine Finset.prod_eq_one fun ℓ _ => Finset.prod_eq_one fun h _ =>
            Finset.prod_eq_one fun d _ => Finset.prod_eq_one fun z _ =>
              Finset.prod_eq_one fun b _ => if_pos (fun hf => by
                dsimp only [rawStar]; rw [dif_neg (by simp [hf])])
        have hP3 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
            if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
                recvStar ℓ h d z b =
                  rawStar ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                    Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
            then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ =>
            Finset.prod_eq_one fun _ _ => if_pos (fun _ _ => rfl)
        rw [hP1, hP2, hP3, mul_one, mul_one, mul_one]
      · rw [if_neg hEq]
        by_contra hne
        have h1 : ∀ ℓ : Fin L,
            (∀ h' d', actIn h' d' = true →
              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                st ℓ.castSucc h = rawRecv ℓ h' d') := fun ℓ => by
          by_contra hc
          have h0 : (∏ ℓ' : Fin L,
              if (∀ h d, actOut h d = true →
                    ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                      rawRecv ℓ' h' d' = st ℓ'.castSucc h) ∧
                 (∀ h' d', actIn h' d' = true →
                    ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                      st ℓ'.castSucc h = rawRecv ℓ' h' d')
              then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ℓ) (if_neg (fun h => hc h.2))
          rw [h0, mul_zero, zero_mul, zero_mul] at hne; exact hne rfl
        have h2 : ∀ ℓ h d z b, actIn h d = false → rawRecv ℓ h d z b = false := fun ℓ h d z b hf => by
          by_contra hc
          have h0 : (∏ ℓ' : Fin L, ∏ h' : Fin H, ∏ d' : Fin D_nbr, ∏ z' : Fin (2 ^ μ), ∏ b' : Fin W_st,
              if actIn h' d' = false → rawRecv ℓ' h' d' z' b' = false then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ℓ) (Finset.prod_eq_zero (Finset.mem_univ h)
              (Finset.prod_eq_zero (Finset.mem_univ d) (Finset.prod_eq_zero (Finset.mem_univ z)
                (Finset.prod_eq_zero (Finset.mem_univ b) (if_neg (fun h => hc (h hf)))))))
          rw [h0, mul_zero, zero_mul] at hne; exact hne rfl
        have h3 : ∀ ℓ h d z b, recv ℓ h d z b =
            rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b := fun ℓ h d z b => by
          by_contra hc
          have h0 : (∏ ℓ' : Fin L, ∏ h' : Fin H, ∏ d' : Fin D_nbr,
              if ∀ (z' : Fin (2 ^ μ)) (b' : Fin W_st),
                  recv ℓ' h' d' z' b' =
                    rawRecv ℓ' h' d' ⟨z'.1 ^^^ (bitsToNat (shiftIn h' d') % 2 ^ μ),
                      Nat.xor_lt_two_pow z'.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b'
              then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ℓ) (Finset.prod_eq_zero (Finset.mem_univ h)
              (Finset.prod_eq_zero (Finset.mem_univ d) (if_neg (fun hall => hc (hall z b)))))
          rw [h0, mul_zero] at hne; exact hne rfl
        have hRawEq : rawRecv = rawStar := by
          funext ℓ h d z b; dsimp only [rawStar]
          by_cases ha : actIn h d = true
          · rw [dif_pos ha]
            obtain ⟨h₂, d₂, haO₂, heid₂, hmsg₂⟩ := h1 ℓ h d ha
            have hsp := Classical.choose_spec (Classical.choose_spec (hTopo.2 h d ha))
            have hEqH := (hOutInj h₂ d₂ _ _ haO₂ hsp.1 (heid₂.trans hsp.2.symm)).1
            have := congrFun (congrFun hmsg₂ z) b
            rw [← this, hEqH]
          · rw [dif_neg ha]; exact h2 ℓ h d z b (Bool.eq_false_iff.mpr ha)
        have hRecEq : recv = recvStar := by
          funext ℓ h d z b; rw [h3 ℓ h d z b, hRawEq]
        exact hEq ⟨hRawEq, hRecEq⟩
    simp_rw [hInner]
    have hSum : ∀ rawRecv,
        (∑ recv, if rawRecv = rawStar ∧ recv = recvStar then rest recvStar else 0) =
        if rawRecv = rawStar then rest recvStar else 0 := fun rawRecv => by
      by_cases hr : rawRecv = rawStar
      · subst hr; simp
      · simp [hr]
    simp_rw [hSum]; simp
  · rw [dif_neg hTopo]
    refine Finset.sum_eq_zero fun rawRecv _ => Finset.sum_eq_zero fun recv _ => ?_
    have h0 : (∏ ℓ : Fin L,
        if (∀ h d, actOut h d = true →
              ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
           (∀ h' d', actIn h' d' = true →
              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                st ℓ.castSucc h = rawRecv ℓ h' d')
        then (1 : K) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin L)) (if_neg ?_)
      rintro ⟨hf, hb⟩
      exact hTopo ⟨fun h d ha => by obtain ⟨h', d', ha', he, _⟩ := hf h d ha; exact ⟨h', d', ha', he⟩,
        fun h' d' ha' => by obtain ⟨h, d, ha, he, _⟩ := hb h' d' ha'; exact ⟨h, d, ha, he⟩⟩
    rw [h0, mul_zero, zero_mul, zero_mul]

/-! ## Section 4: Size-Bound Arithmetic Helper -/

private lemma lgv_size_arith
    (C_bv : ℕ) (C_lk C_rt ζ κ : ℝ) (hClk : 0 < C_lk) (hCrt : 0 < C_rt)
    (H μ L D_nbr W_wit W_st w_chk B_e B_c totIn : ℕ)
    (L_msg K_chk M_st h_st M_tot u_init u_step u_out : ℕ)
    (N_init_sz N_step_sum N_out_sz N_rt_sz N_xor_sz N_sz : ℕ)
    (h1_K : 1 ≤ K_chk) (hMtot : M_tot = H * 2 ^ μ)
    (hWitLe : W_wit ≤ u_init) (hStLe1 : W_st ≤ u_init) (hStLe2 : W_st ≤ u_step)
    (hInit : (N_init_sz : ℝ) ≤
      (C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
      (C_bv : ℝ) * ((M_tot * u_init + 2 ^ u_init * u_init + 1 : ℕ) : ℝ))
    (hStep : (N_step_sum : ℝ) ≤
      (L : ℝ) * ((C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
      (C_bv : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)))
    (hOut : (N_out_sz : ℝ) ≤
      (C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ)) +
      (C_bv : ℝ) * ((M_tot * u_out + 2 ^ u_out * u_out + 1 : ℕ) : ℝ))
    (hRt : (N_rt_sz : ℝ) ≤
      (C_bv : ℝ) *
        ((((H * D_nbr + H * D_nbr) *
            ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) +
          C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ))
    (hXor : N_xor_sz ≤ C_bv * (2 ^ μ * (μ + 1) * W_st + μ + 1))
    (hTot : N_sz ≤
      3 * (N_init_sz + N_step_sum + N_out_sz + L * N_rt_sz +
        L * H * D_nbr * N_xor_sz + L * H * D_nbr * 2 ^ μ * W_st * 3) +
      (H * 2 ^ μ * W_wit + (L + 1) * H * 2 ^ μ * W_st + 2 * L * H * D_nbr * 2 ^ μ * W_st) + totIn) :
    (N_sz : ℝ) ≤
      ((60 * C_bv + 60 : ℕ) : ℝ) * (
        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
        ((M_tot * (u_init + L * u_step + u_out) +
          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
          totIn + L + 1 : ℕ) : ℝ) +
        (L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  have h1Be : 1 + B_e ≤ K_chk * (B_e + B_c + w_chk + 1) := by
    have : 1 * (B_e + B_c + w_chk + 1) ≤ K_chk * (B_e + B_c + w_chk + 1) := Nat.mul_le_mul_right _ h1_K
    omega
  have hRtNat : (H * D_nbr + H * D_nbr) * ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) ≤
      4 * (H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1))) := by
    have hle : (1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1) ≤ 2 * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) := by omega
    calc (H * D_nbr + H * D_nbr) * ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1))
        = 2 * (H * D_nbr) * ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) := by ring
      _ ≤ 2 * (H * D_nbr) * (2 * (L_msg + K_chk * (B_e + B_c + w_chk + 1))) := Nat.mul_le_mul_left _ hle
      _ = 4 * (H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1))) := by ring
  have hXorPart : L * H * D_nbr * N_xor_sz ≤ C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) := by
    calc L * H * D_nbr * N_xor_sz
        ≤ L * H * D_nbr * (C_bv * (2 ^ μ * (μ + 1) * W_st + μ + 1)) := Nat.mul_le_mul_left _ hXor
      _ = C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) := by ring
  have hPinPart : L * H * D_nbr * 2 ^ μ * W_st ≤ L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) := by
    have h1 : 2 ^ μ * W_st ≤ 2 ^ μ * (μ + 1) * W_st + μ + 1 := by
      have : 2 ^ μ * 1 * W_st ≤ 2 ^ μ * (μ + 1) * W_st :=
        Nat.mul_le_mul_right W_st (Nat.mul_le_mul_left (2 ^ μ) (by omega))
      rw [mul_one] at this; omega
    calc L * H * D_nbr * 2 ^ μ * W_st = L * H * D_nbr * (2 ^ μ * W_st) := by ring
      _ ≤ L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) := Nat.mul_le_mul_left _ h1
  have hPin3 : L * H * D_nbr * 2 ^ μ * W_st * 3 ≤ 3 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) := by
    omega
  have hIntPart : H * 2 ^ μ * W_wit + (L + 1) * H * 2 ^ μ * W_st + 2 * L * H * D_nbr * 2 ^ μ * W_st ≤
      2 * (M_tot * (u_init + L * u_step + u_out)) + 2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) := by
    have h1 : M_tot * W_wit ≤ M_tot * u_init := Nat.mul_le_mul_left _ hWitLe
    have h2 : M_tot * W_st ≤ M_tot * u_init := Nat.mul_le_mul_left _ hStLe1
    have h3 : L * M_tot * W_st ≤ M_tot * (L * u_step) := by
      have : L * W_st ≤ L * u_step := Nat.mul_le_mul_left L hStLe2
      calc L * M_tot * W_st = M_tot * (L * W_st) := by ring
        _ ≤ M_tot * (L * u_step) := Nat.mul_le_mul_left _ this
    have hExp : (L + 1) * H * 2 ^ μ * W_st = L * M_tot * W_st + M_tot * W_st := by rw [hMtot]; ring
    have hDist : M_tot * (u_init + L * u_step + u_out) = M_tot * u_init + M_tot * (L * u_step) + M_tot * u_out := by ring
    have h2Pin : 2 * L * H * D_nbr * 2 ^ μ * W_st = 2 * (L * H * D_nbr * 2 ^ μ * W_st) := by ring
    rw [← hMtot]
    omega
  have hTotR : (N_sz : ℝ) ≤
      3 * ((N_init_sz : ℝ) + (N_step_sum : ℝ) + (N_out_sz : ℝ) + (L : ℝ) * (N_rt_sz : ℝ) +
        ((C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) : ℕ) : ℝ) +
        3 * ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ)) +
      ((2 * (M_tot * (u_init + L * u_step + u_out)) +
        2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn : ℕ) : ℝ) := by
    have hNat : N_sz ≤
        3 * (N_init_sz + N_step_sum + N_out_sz + L * N_rt_sz +
          C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) +
          3 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1))) +
        (2 * (M_tot * (u_init + L * u_step + u_out)) +
          2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn) := by omega
    have hR : (N_sz : ℝ) ≤ ((3 * (N_init_sz + N_step_sum + N_out_sz + L * N_rt_sz +
          C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) +
          3 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1))) +
        (2 * (M_tot * (u_init + L * u_step + u_out)) +
          2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn) : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hR ⊢; linarith
  have hRtL : (L : ℝ) * (N_rt_sz : ℝ) ≤
      (C_bv : ℝ) *
        (4 * ((L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) + (L : ℝ)) +
      (C_bv : ℝ) * ((L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
    have h1 := mul_le_mul_of_nonneg_left hRt (Nat.cast_nonneg (α := ℝ) L)
    have hRN : (((H * D_nbr + H * D_nbr) *
        ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) ≤
        4 * ((H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) := by exact_mod_cast hRtNat
    have hRN2 : (L : ℝ) * (((H * D_nbr + H * D_nbr) *
        ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) ≤
        4 * ((L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) + (L : ℝ) := by
      have hL1 := mul_le_mul_of_nonneg_left hRN (Nat.cast_nonneg (α := ℝ) L)
      push_cast at hL1 ⊢; linarith
    have hC1 := mul_le_mul_of_nonneg_left hRN2 (Nat.cast_nonneg (α := ℝ) C_bv)
    have hDist : (L : ℝ) * ((C_bv : ℝ) *
        ((((H * D_nbr + H * D_nbr) *
            ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) +
          C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) =
        (C_bv : ℝ) * ((L : ℝ) * (((H * D_nbr + H * D_nbr) *
            ((1 + B_e + L_msg) + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ)) +
        (C_bv : ℝ) * ((L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by ring
    linarith
  let A : ℝ := C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
      (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
      ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ)))
  let B_nat : ℕ := M_tot * (u_init + L * u_step + u_out) +
      2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
      L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
      L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
      totIn + L + 1
  let R_rt : ℝ := (L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ
  have hA0 : 0 ≤ A := by
    have ha : (0 : ℝ) ≤ ((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hb : (0 : ℝ) ≤ (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by positivity) _)
    have hc : (0 : ℝ) ≤ ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (le_of_lt hClk) (by linarith)
  have hR0 : 0 ≤ R_rt :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hCrt)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hB0 : (0 : ℝ) ≤ (B_nat : ℝ) := Nat.cast_nonneg _
  have hNatC : (M_tot * u_init + 2 ^ u_init * u_init + 1) +
      L * (M_tot * u_step + 2 ^ u_step * u_step + 1) +
      (M_tot * u_out + 2 ^ u_out * u_out + 1) +
      (4 * (L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1))) + L) +
      L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) ≤ 5 * B_nat := by
    have hDist : M_tot * (u_init + L * u_step + u_out) = M_tot * u_init + L * (M_tot * u_step) + M_tot * u_out := by ring
    have hLstep : L * (M_tot * u_step + 2 ^ u_step * u_step + 1) = L * (M_tot * u_step) + L * 2 ^ u_step * u_step + L := by ring
    dsimp only [B_nat]; omega
  have hNatC_R : (C_bv : ℝ) * (((M_tot * u_init + 2 ^ u_init * u_init + 1 : ℕ) : ℝ) +
      (L : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ) +
      ((M_tot * u_out + 2 ^ u_out * u_out + 1 : ℕ) : ℝ) +
      (4 * ((L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) + (L : ℝ)) +
      ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ)) ≤
      (C_bv : ℝ) * (5 * (B_nat : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hR : (((M_tot * u_init + 2 ^ u_init * u_init + 1) +
        L * (M_tot * u_step + 2 ^ u_step * u_step + 1) +
        (M_tot * u_out + 2 ^ u_out * u_out + 1) +
        (4 * (L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1))) + L) +
        L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ) ≤
        ((5 * B_nat : ℕ) : ℝ) := by exact_mod_cast hNatC
    push_cast at hR ⊢; linarith
  have hNatNoC : 9 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) +
      (2 * (M_tot * (u_init + L * u_step + u_out)) +
       2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn) ≤ 11 * B_nat := by
    dsimp only [B_nat]; omega
  have hNatNoC_R : (9 * ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ) +
      ((2 * (M_tot * (u_init + L * u_step + u_out)) +
        2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn : ℕ) : ℝ)) ≤
      11 * (B_nat : ℝ) := by
    have hR : ((9 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) +
        (2 * (M_tot * (u_init + L * u_step + u_out)) +
         2 * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) + totIn) : ℕ) : ℝ) ≤
        ((11 * B_nat : ℕ) : ℝ) := by exact_mod_cast hNatNoC
    push_cast at hR ⊢; linarith
  have hStep4 : (N_init_sz : ℝ) + (N_step_sum : ℝ) + (N_out_sz : ℝ) + (L : ℝ) * (N_rt_sz : ℝ) +
      ((C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) : ℕ) : ℝ) ≤
      (C_bv : ℝ) * A + (C_bv : ℝ) * R_rt + (C_bv : ℝ) * (5 * (B_nat : ℝ)) := by
    have hEqA : (C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
        (L : ℝ) * ((C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ))) +
        (C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ)) = (C_bv : ℝ) * A := by
      dsimp only [A]; ring
    have hPushC : ((C_bv * (L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1)) : ℕ) : ℝ) =
        (C_bv : ℝ) * ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ) := by push_cast; ring
    have hDistStep : (L : ℝ) * ((C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
        (C_bv : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)) =
        (L : ℝ) * ((C_bv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ))) +
        (C_bv : ℝ) * ((L : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)) := by ring
    have hEqNat : (C_bv : ℝ) * ((M_tot * u_init + 2 ^ u_init * u_init + 1 : ℕ) : ℝ) +
        (C_bv : ℝ) * ((L : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)) +
        (C_bv : ℝ) * ((M_tot * u_out + 2 ^ u_out * u_out + 1 : ℕ) : ℝ) +
        (C_bv : ℝ) * (4 * ((L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) + (L : ℝ)) +
        (C_bv : ℝ) * ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ) =
        (C_bv : ℝ) * (((M_tot * u_init + 2 ^ u_init * u_init + 1 : ℕ) : ℝ) +
          (L : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ) +
          ((M_tot * u_out + 2 ^ u_out * u_out + 1 : ℕ) : ℝ) +
          (4 * ((L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) : ℕ) : ℝ) + (L : ℝ)) +
          ((L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) : ℕ) : ℝ)) := by ring
    rw [hPushC]; rw [hDistStep] at hStep
    linarith [hInit, hStep, hOut, hRtL, hEqA, hEqNat, hNatC_R]
  have hComb : (N_sz : ℝ) ≤ 3 * (C_bv : ℝ) * A + 3 * (C_bv : ℝ) * R_rt + (15 * (C_bv : ℝ) + 11) * (B_nat : ℝ) := by
    linarith [hTotR, hStep4, hNatNoC_R]
  have hC1 : 3 * (C_bv : ℝ) ≤ ((60 * C_bv + 60 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) C_bv]
  have hC2 : 15 * (C_bv : ℝ) + 11 ≤ ((60 * C_bv + 60 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) C_bv]
  have h1 := mul_le_mul_of_nonneg_right hC1 hA0
  have h2 := mul_le_mul_of_nonneg_right hC1 hR0
  have h3 := mul_le_mul_of_nonneg_right hC2 hB0
  change (N_sz : ℝ) ≤ ((60 * C_bv + 60 : ℕ) : ℝ) * (A + (B_nat : ℝ) + R_rt)
  linarith

/-! ## Section 4b: Standalone Routing & XOR Wire-Decoding Helpers -/

private def gridRtWire
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ) (ℓ : Fin L)
    (p : Fin (H * D_nbr * (1 + B_e + 2 ^ μ * W_st) + H * D_nbr * (1 + B_e + 2 ^ μ * W_st))) :
    ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
     (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) ⊕
    Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) :=
  let outSlotW := 1 + B_e
  let inSlotW := 1 + B_e + μ
  let topoOutW := H * D_nbr * outSlotW
  let rtRecW := 1 + B_e + 2 ^ μ * W_st
  have hrecPos : 0 < rtRecW := by dsimp only [rtRecW]; omega
  if hS : p.1 < H * D_nbr * rtRecW then
    let pair := p.1 / rtRecW
    let off := p.1 % rtRecW
    have hpair : pair < H * D_nbr := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hS (mul_comm _ _))
    have hDpos : 0 < D_nbr := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hpair; exact Nat.not_lt_zero _ hpair
    let h : Fin H := ⟨pair / D_nbr, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hpair (mul_comm _ _))⟩
    if h0 : off = 0 then
      Sum.inr ⟨pair * outSlotW, by
        have hm := Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt hpair)
        rw [Nat.succ_mul] at hm; dsimp only [topoOutW, outSlotW] at hm ⊢; omega⟩
    else if h1 : off < 1 + B_e then
      Sum.inr ⟨pair * outSlotW + 1 + (off - 1), by
        have hm := Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt hpair)
        rw [Nat.succ_mul] at hm; dsimp only [topoOutW, outSlotW] at hm ⊢; omega⟩
    else
      let q := off - 1 - B_e
      have hq : q < 2 ^ μ * W_st := by
        have : off < rtRecW := Nat.mod_lt _ hrecPos; dsimp only [rtRecW] at this; omega
      have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
        rw [h0', mul_zero] at hq; exact Nat.not_lt_zero _ hq
      Sum.inl (Sum.inr (Sum.inl (ℓ.castSucc, h,
        ⟨q / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (mul_comm _ _))⟩,
        ⟨q % W_st, Nat.mod_lt _ hWpos⟩)))
  else
    let remD := p.1 - H * D_nbr * rtRecW
    have hDlt : remD < H * D_nbr * rtRecW := by
      have hp : p.1 < H * D_nbr * rtRecW + H * D_nbr * rtRecW := p.2; omega
    let pair := remD / rtRecW
    let off := remD % rtRecW
    have hpair : pair < H * D_nbr := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hDlt (mul_comm _ _))
    have hDpos : 0 < D_nbr := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hpair; exact Nat.not_lt_zero _ hpair
    let h : Fin H := ⟨pair / D_nbr, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hpair (mul_comm _ _))⟩
    let d : Fin D_nbr := ⟨pair % D_nbr, Nat.mod_lt _ hDpos⟩
    if h0 : off = 0 then
      Sum.inr ⟨topoOutW + pair * inSlotW, by
        have hm := Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt hpair)
        rw [Nat.succ_mul] at hm; dsimp only [topoOutW, outSlotW, inSlotW] at hm ⊢; omega⟩
    else if h1 : off < 1 + B_e then
      Sum.inr ⟨topoOutW + pair * inSlotW + 1 + (off - 1), by
        have hm := Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt hpair)
        rw [Nat.succ_mul] at hm; dsimp only [topoOutW, outSlotW, inSlotW] at hm ⊢; omega⟩
    else
      let q := off - 1 - B_e
      have hq : q < 2 ^ μ * W_st := by
        have : off < rtRecW := Nat.mod_lt _ hrecPos; dsimp only [rtRecW] at this; omega
      have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
        rw [h0', mul_zero] at hq; exact Nat.not_lt_zero _ hq
      Sum.inl (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d,
        ⟨q / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (mul_comm _ _))⟩,
        ⟨q % W_st, Nat.mod_lt _ hWpos⟩))))

private lemma gridRt_eval {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (N_rt : TensorNet K (H * D_nbr * (1 + B_e + 2 ^ μ * W_st) + H * D_nbr * (1 + B_e + 2 ^ μ * W_st)))
    (hRtE : ∀ y : Fin (H * D_nbr * (1 + B_e + 2 ^ μ * W_st) + H * D_nbr * (1 + B_e + 2 ^ μ * W_st)) → Bool,
      let recW := 1 + B_e + 2 ^ μ * W_st
      let fAO (h : Fin H) (d : Fin D_nbr) := y ⟨(h.1 * D_nbr + d.1) * recW, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      let fEO (h : Fin H) (d : Fin D_nbr) := bitsToNat fun b : Fin B_e => y ⟨(h.1 * D_nbr + d.1) * recW + 1 + b.1, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      let fMO (h : Fin H) (d : Fin D_nbr) (q : Fin (2 ^ μ * W_st)) := y ⟨(h.1 * D_nbr + d.1) * recW + 1 + B_e + q.1, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      let fAI (h : Fin H) (d : Fin D_nbr) := y ⟨H * D_nbr * recW + (h.1 * D_nbr + d.1) * recW, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      let fEI (h : Fin H) (d : Fin D_nbr) := bitsToNat fun b : Fin B_e => y ⟨H * D_nbr * recW + (h.1 * D_nbr + d.1) * recW + 1 + b.1, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      let fMI (h : Fin H) (d : Fin D_nbr) (q : Fin (2 ^ μ * W_st)) := y ⟨H * D_nbr * recW + (h.1 * D_nbr + d.1) * recW + 1 + B_e + q.1, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm
        dsimp only [recW] at hm ⊢; omega⟩
      (∀ h₁ d₁ h₂ d₂, fAO h₁ d₁ = true → fAO h₂ d₂ = true → fEO h₁ d₁ = fEO h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
      (∀ h₁ d₁ h₂ d₂, fAI h₁ d₁ = true → fAI h₂ d₂ = true → fEI h₁ d₁ = fEI h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
      N_rt.eval y =
        if (∀ h d, fAO h d = true → ∃ h' d', fAI h' d' = true ∧ fEI h' d' = fEO h d ∧ fMI h' d' = fMO h d) ∧
           (∀ h' d', fAI h' d' = true → ∃ h d, fAO h d = true ∧ fEO h d = fEI h' d' ∧ fMO h d = fMI h' d')
        then 1 else 0)
    (x : Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rawRecv recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)
    (actOut : Fin H → Fin D_nbr → Bool) (eidOut : Fin H → Fin D_nbr → ℕ)
    (actIn : Fin H → Fin D_nbr → Bool) (eidIn : Fin H → Fin D_nbr → ℕ)
    (hActOut : ∀ h d, actOut h d = x ⟨(h.1 * D_nbr + d.1) * (1 + B_e), by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩)
    (hEidOut : ∀ h d, eidOut h d = bitsToNat fun b : Fin B_e => x ⟨(h.1 * D_nbr + d.1) * (1 + B_e) + 1 + b.1, by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩)
    (hActIn : ∀ h d, actIn h d = x ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ), by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩)
    (hEidIn : ∀ h d, eidIn h d = bitsToNat fun b : Fin B_e => x ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ) + 1 + b.1, by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩)
    (hOutInj : ∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true → eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂)
    (hInInj : ∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true → eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂)
    (ℓ : Fin L) :
    let a : ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
             (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) → Bool := fun iv =>
      match iv with
      | Sum.inl (h, z, b) => ω h z b
      | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
      | Sum.inr (Sum.inr (Sum.inl (ℓ', h, d, z, b))) => rawRecv ℓ' h d z b
      | Sum.inr (Sum.inr (Sum.inr (ℓ', h, d, z, b))) => recv ℓ' h d z b
    N_rt.eval (fun p => Sum.elim a x (gridRtWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ p)) =
      if (∀ h d, actOut h d = true →
            ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧ rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
         (∀ h' d', actIn h' d' = true →
            ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧ st ℓ.castSucc h = rawRecv ℓ h' d')
      then 1 else 0 := by
  intro a
  let rtRecW := 1 + B_e + 2 ^ μ * W_st
  let yRt := fun p : Fin (H * D_nbr * rtRecW + H * D_nbr * rtRecW) =>
    Sum.elim a x (gridRtWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ p)
  have hrecPos : 0 < rtRecW := by dsimp only [rtRecW]; omega
  have hPairLt : ∀ (h : Fin H) (d : Fin D_nbr), h.1 * D_nbr + d.1 < H * D_nbr := fun h d => by
    have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
  have hAO : ∀ (h : Fin H) (d : Fin D_nbr) (hlt : (h.1 * D_nbr + d.1) * rtRecW < H * D_nbr * rtRecW + H * D_nbr * rtRecW),
      yRt ⟨(h.1 * D_nbr + d.1) * rtRecW, hlt⟩ = actOut h d := fun h d hlt => by
    rw [hActOut h d]; dsimp only [yRt, gridRtWire]
    have hS : (h.1 * D_nbr + d.1) * rtRecW < H * D_nbr * rtRecW := by
      have hm := Nat.mul_le_mul_right rtRecW (Nat.succ_le_of_lt (hPairLt h d)); rw [Nat.succ_mul] at hm; omega
    rw [dif_pos hS, dif_pos (Nat.mul_mod_left _ _)]
    dsimp only [Sum.elim]; exact congrArg x (Fin.ext (by dsimp only; rw [Nat.mul_div_cancel _ hrecPos]))
  have hEO : ∀ (h : Fin H) (d : Fin D_nbr)
      (hlt : ∀ b : Fin B_e, (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 < H * D_nbr * rtRecW + H * D_nbr * rtRecW),
      bitsToNat (fun b : Fin B_e => yRt ⟨(h.1 * D_nbr + d.1) * rtRecW + 1 + b.1, hlt b⟩) = eidOut h d := fun h d hlt => by
    rw [hEidOut h d]; congr 1; funext b; dsimp only [yRt, gridRtWire]
    have hS : (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 < H * D_nbr * rtRecW := by
      have hm := Nat.mul_le_mul_right rtRecW (Nat.succ_le_of_lt (hPairLt h d))
      rw [Nat.succ_mul] at hm; dsimp only [rtRecW] at hm ⊢; omega
    have hrew : (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 = (1 + b.1) + (h.1 * D_nbr + d.1) * rtRecW := by omega
    have hdiv : ((h.1 * D_nbr + d.1) * rtRecW + 1 + b.1) / rtRecW = h.1 * D_nbr + d.1 := by
      rw [hrew, Nat.add_mul_div_right _ _ hrecPos, Nat.div_eq_of_lt (by dsimp only [rtRecW]; omega), zero_add]
    have hmod : ((h.1 * D_nbr + d.1) * rtRecW + 1 + b.1) % rtRecW = 1 + b.1 := by
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [rtRecW]; omega)]
    rw [dif_pos hS, dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
    dsimp only [Sum.elim]; exact congrArg x (Fin.ext (by dsimp only; rw [hdiv, hmod]; omega))
  have hAI : ∀ (h : Fin H) (d : Fin D_nbr)
      (hlt : H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW < H * D_nbr * rtRecW + H * D_nbr * rtRecW),
      yRt ⟨H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW, hlt⟩ = actIn h d := fun h d hlt => by
    rw [hActIn h d]; dsimp only [yRt, gridRtWire]
    rw [dif_neg (by dsimp only [rtRecW]; omega), dif_pos (by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _)]
    dsimp only [Sum.elim]
    exact congrArg x (Fin.ext (by dsimp only; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hrecPos]))
  have hEI : ∀ (h : Fin H) (d : Fin D_nbr)
      (hlt : ∀ b : Fin B_e, H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 < H * D_nbr * rtRecW + H * D_nbr * rtRecW),
      bitsToNat (fun b : Fin B_e => yRt ⟨H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1, hlt b⟩) = eidIn h d := fun h d hlt => by
    rw [hEidIn h d]; congr 1; funext b; dsimp only [yRt, gridRtWire]
    have hsub : H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 - H * D_nbr * rtRecW =
        (1 + b.1) + (h.1 * D_nbr + d.1) * rtRecW := by omega
    have hdiv : (H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 - H * D_nbr * rtRecW) / rtRecW =
        h.1 * D_nbr + d.1 := by
      rw [hsub, Nat.add_mul_div_right _ _ hrecPos, Nat.div_eq_of_lt (by dsimp only [rtRecW]; omega), zero_add]
    have hmod : (H * D_nbr * rtRecW + (h.1 * D_nbr + d.1) * rtRecW + 1 + b.1 - H * D_nbr * rtRecW) % rtRecW =
        1 + b.1 := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [rtRecW]; omega)]
    rw [dif_neg (by dsimp only [rtRecW]; omega), dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
    dsimp only [Sum.elim]; exact congrArg x (Fin.ext (by dsimp only; rw [hdiv, hmod]; omega))
  have hMsgEq : ∀ (h h' : Fin H) (d d' : Fin D_nbr)
      (hltO : ∀ q : Fin (2 ^ μ * W_st), (h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1 < H * D_nbr * rtRecW + H * D_nbr * rtRecW)
      (hltI : ∀ q : Fin (2 ^ μ * W_st), H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1 < H * D_nbr * rtRecW + H * D_nbr * rtRecW),
      ((fun q : Fin (2 ^ μ * W_st) => yRt ⟨H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1, hltI q⟩) =
       (fun q : Fin (2 ^ μ * W_st) => yRt ⟨(h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1, hltO q⟩)) ↔
      rawRecv ℓ h' d' = st ℓ.castSucc h := fun h h' d d' hltO hltI => by
    have hDpos : 0 < D_nbr := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
    have hMO : ∀ q : Fin (2 ^ μ * W_st),
        yRt ⟨(h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1, hltO q⟩ =
        st ℓ.castSucc h ⟨q.1 / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.2 (mul_comm _ _))⟩
          ⟨q.1 % W_st, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
            Nat.not_lt_zero _ (lt_of_lt_of_eq q.2 (by rw [h0, mul_zero])))⟩ := fun q => by
      dsimp only [yRt, gridRtWire]
      have hS : (h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1 < H * D_nbr * rtRecW := by
        have hm := Nat.mul_le_mul_right rtRecW (Nat.succ_le_of_lt (hPairLt h d))
        rw [Nat.succ_mul] at hm; dsimp only [rtRecW] at hm ⊢; omega
      have hrew : (h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1 =
          (1 + B_e + q.1) + (h.1 * D_nbr + d.1) * rtRecW := by omega
      have hdiv : ((h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1) / rtRecW = h.1 * D_nbr + d.1 := by
        rw [hrew, Nat.add_mul_div_right _ _ hrecPos, Nat.div_eq_of_lt (by dsimp only [rtRecW]; omega), zero_add]
      have hmod : ((h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1) % rtRecW = 1 + B_e + q.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [rtRecW]; omega)]
      rw [dif_pos hS, dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
      have hh : (h.1 * D_nbr + d.1) / D_nbr = h.1 := by
        rw [mul_comm h.1 D_nbr, Nat.mul_add_div hDpos, Nat.div_eq_of_lt d.2, add_zero]
      have hsub' : ((h.1 * D_nbr + d.1) * rtRecW + 1 + B_e + q.1) % rtRecW - 1 - B_e = q.1 := by
        rw [hmod]; omega
      dsimp only [Sum.elim, a]
      exact apply3_congr (st ℓ.castSucc)
        (Fin.ext (by dsimp only; rw [hdiv, hh]))
        (Fin.ext (by dsimp only; rw [hsub']))
        (Fin.ext (by dsimp only; rw [hsub']))
    have hMI : ∀ q : Fin (2 ^ μ * W_st),
        yRt ⟨H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1, hltI q⟩ =
        rawRecv ℓ h' d' ⟨q.1 / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.2 (mul_comm _ _))⟩
          ⟨q.1 % W_st, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
            Nat.not_lt_zero _ (lt_of_lt_of_eq q.2 (by rw [h0, mul_zero])))⟩ := fun q => by
      dsimp only [yRt, gridRtWire]
      have hsub : H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1 - H * D_nbr * rtRecW =
          (1 + B_e + q.1) + (h'.1 * D_nbr + d'.1) * rtRecW := by omega
      have hdiv : (H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1 - H * D_nbr * rtRecW) / rtRecW =
          h'.1 * D_nbr + d'.1 := by
        rw [hsub, Nat.add_mul_div_right _ _ hrecPos, Nat.div_eq_of_lt (by dsimp only [rtRecW]; omega), zero_add]
      have hmod : (H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1 - H * D_nbr * rtRecW) % rtRecW =
          1 + B_e + q.1 := by
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [rtRecW]; omega)]
      rw [dif_neg (by dsimp only [rtRecW]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
      have hh : (h'.1 * D_nbr + d'.1) / D_nbr = h'.1 := by
        rw [mul_comm h'.1 D_nbr, Nat.mul_add_div hDpos, Nat.div_eq_of_lt d'.2, add_zero]
      have hd : (h'.1 * D_nbr + d'.1) % D_nbr = d'.1 := by
        rw [mul_comm h'.1 D_nbr, Nat.mul_add_mod, Nat.mod_eq_of_lt d'.2]
      have hsub' : (H * D_nbr * rtRecW + (h'.1 * D_nbr + d'.1) * rtRecW + 1 + B_e + q.1 - H * D_nbr * rtRecW) % rtRecW - 1 - B_e = q.1 := by
        rw [hmod]; omega
      dsimp only [Sum.elim, a]
      exact apply4_congr (rawRecv ℓ)
        (Fin.ext (by dsimp only; rw [hdiv, hh]))
        (Fin.ext (by dsimp only; rw [hdiv, hd]))
        (Fin.ext (by dsimp only; rw [hsub']))
        (Fin.ext (by dsimp only; rw [hsub']))
    constructor
    · intro hEq; funext z b
      have hWpos : 0 < W_st := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
      let q : Fin (2 ^ μ * W_st) := ⟨z.1 * W_st + b.1, by
        have hm := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt z.2); rw [Nat.succ_mul] at hm; omega⟩
      have hq := congrFun hEq q
      rw [hMI q, hMO q] at hq
      have hzd : q.1 / W_st = z.1 := by
        dsimp only [q]; rw [mul_comm z.1 W_st, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.2, add_zero]
      have hbm : q.1 % W_st = b.1 := by
        dsimp only [q]; rw [mul_comm z.1 W_st, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      simpa [hzd, hbm] using hq
    · intro hEq; funext q; rw [hMI q, hMO q, hEq]
  dsimp only [rtRecW] at hAO hEO hAI hEI hMsgEq
  have hRtEval := hRtE yRt
    (fun h₁ d₁ h₂ d₂ ha1 ha2 he => by
      dsimp only at ha1 ha2 he
      rw [hAO h₁ d₁ _] at ha1; rw [hAO h₂ d₂ _] at ha2
      rw [hEO h₁ d₁ _, hEO h₂ d₂ _] at he
      exact hOutInj h₁ d₁ h₂ d₂ ha1 ha2 he)
    (fun h₁ d₁ h₂ d₂ ha1 ha2 he => by
      dsimp only at ha1 ha2 he
      rw [hAI h₁ d₁ _] at ha1; rw [hAI h₂ d₂ _] at ha2
      rw [hEI h₁ d₁ _, hEI h₂ d₂ _] at he
      exact hInInj h₁ d₁ h₂ d₂ ha1 ha2 he)
  rw [hRtEval]; congr 1; apply propext
  dsimp only
  refine and_congr ?_ ?_
  · refine forall_congr' fun h => forall_congr' fun d => ?_
    rw [hAO h d _]; refine imp_congr_right fun _ => exists_congr fun h' => exists_congr fun d' => ?_
    rw [hAI h' d' _, hEI h' d' _, hEO h d _, hMsgEq h h' d d' _ _]
  · refine forall_congr' fun h' => forall_congr' fun d' => ?_
    rw [hAI h' d' _]; refine imp_congr_right fun _ => exists_congr fun h => exists_congr fun d => ?_
    rw [hAO h d _, hEO h d _, hEI h' d' _]
    exact and_congr_right fun _ => and_congr_right fun _ => (eq_comm.trans (hMsgEq h h' d d' _ _)).trans eq_comm

private def gridXorWire
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ) (ℓ : Fin L) (h : Fin H) (d : Fin D_nbr)
    (p : Fin (μ + 2 ^ μ * W_st + 2 ^ μ * W_st)) :
    ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
     (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) ⊕
    Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) :=
  if h1 : p.1 < μ then
    Sum.inr ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ) + 1 + B_e + p.1, by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0)
      rw [Nat.succ_mul] at hm; omega⟩
  else if h2 : p.1 < μ + 2 ^ μ * W_st then
    let q := p.1 - μ
    have hq : q < 2 ^ μ * W_st := by omega
    have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hq; exact Nat.not_lt_zero _ hq
    Sum.inl (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d,
      ⟨q / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (mul_comm _ _))⟩,
      ⟨q % W_st, Nat.mod_lt _ hWpos⟩))))
  else
    let q := p.1 - μ - 2 ^ μ * W_st
    have hq : q < 2 ^ μ * W_st := by have hp : p.1 < μ + 2 ^ μ * W_st + 2 ^ μ * W_st := p.2; omega
    have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hq; exact Nat.not_lt_zero _ hq
    Sum.inl (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d,
      ⟨q / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (mul_comm _ _))⟩,
      ⟨q % W_st, Nat.mod_lt _ hWpos⟩))))

private lemma gridXor_eval {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (N_xor : TensorNet K (μ + 2 ^ μ * W_st + 2 ^ μ * W_st))
    (hXorE : ∀ y,
      N_xor.eval y =
        if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
            y ⟨μ + 2 ^ μ * W_st + z.1 * W_st + b.1, by
              have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt z.2); rw [Nat.succ_mul] at h1; omega⟩ =
            y ⟨μ + (z.1 ^^^ (bitsToNat (fun j : Fin μ => y ⟨j.1, by omega⟩) % 2 ^ μ)) * W_st + b.1, by
              have hxor : z.1 ^^^ (bitsToNat (fun j : Fin μ => y ⟨j.1, by omega⟩) % 2 ^ μ) < 2 ^ μ :=
                Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))
              have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt hxor); rw [Nat.succ_mul] at h1; omega⟩
        then 1 else 0)
    (x : Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rawRecv recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)
    (shiftIn : Fin H → Fin D_nbr → Fin μ → Bool)
    (hShiftIn : ∀ h d j, shiftIn h d j =
      x ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ) + 1 + B_e + j.1, by
        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩)
    (ℓ : Fin L) (h : Fin H) (d : Fin D_nbr) :
    let a : ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
             (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) → Bool := fun iv =>
      match iv with
      | Sum.inl (h, z, b) => ω h z b
      | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
      | Sum.inr (Sum.inr (Sum.inl (ℓ', h, d, z, b))) => rawRecv ℓ' h d z b
      | Sum.inr (Sum.inr (Sum.inr (ℓ', h, d, z, b))) => recv ℓ' h d z b
    N_xor.eval (fun p => Sum.elim a x (gridXorWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ h d p)) =
      if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
          recv ℓ h d z b =
            rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
      then 1 else 0 := by
  intro a
  rw [hXorE]; congr 1; apply propext
  have hT : (fun j : Fin μ => Sum.elim a x (gridXorWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ h d
      ⟨j.1, by omega⟩)) = shiftIn h d := by
    funext j; rw [hShiftIn h d j]; dsimp only [gridXorWire]; rw [dif_pos j.2]; rfl
  have hInX : ∀ (z : Fin (2 ^ μ)) (b : Fin W_st) (hlt : μ + z.1 * W_st + b.1 < μ + 2 ^ μ * W_st + 2 ^ μ * W_st),
      Sum.elim a x (gridXorWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ h d ⟨μ + z.1 * W_st + b.1, hlt⟩) =
      rawRecv ℓ h d z b := fun z b hlt => by
    have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt z.2); rw [Nat.succ_mul] at h1
    have hWpos : 0 < W_st := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
    dsimp only [gridXorWire]
    rw [dif_neg (by omega), dif_pos (by omega)]
    have hsub : μ + z.1 * W_st + b.1 - μ = z.1 * W_st + b.1 := by omega
    have hd : (μ + z.1 * W_st + b.1 - μ) / W_st = z.1 := by
      rw [hsub, mul_comm z.1 W_st, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.2, add_zero]
    have hm : (μ + z.1 * W_st + b.1 - μ) % W_st = b.1 := by
      rw [hsub, mul_comm z.1 W_st, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
    dsimp only [Sum.elim, a]
    exact congrArg₂ (rawRecv ℓ h d) (Fin.ext hd) (Fin.ext hm)
  have hOutX : ∀ (z : Fin (2 ^ μ)) (b : Fin W_st) (hlt : μ + 2 ^ μ * W_st + z.1 * W_st + b.1 < μ + 2 ^ μ * W_st + 2 ^ μ * W_st),
      Sum.elim a x (gridXorWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ h d ⟨μ + 2 ^ μ * W_st + z.1 * W_st + b.1, hlt⟩) =
      recv ℓ h d z b := fun z b hlt => by
    have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt z.2); rw [Nat.succ_mul] at h1
    have hWpos : 0 < W_st := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
    dsimp only [gridXorWire]
    rw [dif_neg (by omega), dif_neg (by omega)]
    have hsub : μ + 2 ^ μ * W_st + z.1 * W_st + b.1 - μ - 2 ^ μ * W_st = z.1 * W_st + b.1 := by omega
    have hd : (μ + 2 ^ μ * W_st + z.1 * W_st + b.1 - μ - 2 ^ μ * W_st) / W_st = z.1 := by
      rw [hsub, mul_comm z.1 W_st, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.2, add_zero]
    have hm : (μ + 2 ^ μ * W_st + z.1 * W_st + b.1 - μ - 2 ^ μ * W_st) % W_st = b.1 := by
      rw [hsub, mul_comm z.1 W_st, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
    dsimp only [Sum.elim, a]
    exact congrArg₂ (recv ℓ h d) (Fin.ext hd) (Fin.ext hm)
  simp_rw [hT, hOutX]
  refine forall_congr' fun z => forall_congr' fun b => ?_
  rw [hInX ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ), Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b _]

private def gridInitWire
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (p : Fin (H * 2 ^ μ * (W_in + W_wit + W_st))) :
    ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
     (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) ⊕
    Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) :=
  let u_init := W_in + W_wit + W_st
  have huPos : 0 < u_init := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (lt_of_lt_of_eq p.2 (by dsimp only [u_init] at h0; rw [h0, mul_zero]))
  let idx := p.1 / u_init
  let off := p.1 % u_init
  have hidx : idx < H * 2 ^ μ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (mul_comm _ _))
  let h : Fin H := ⟨idx / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
  let z : Fin (2 ^ μ) := ⟨idx % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩
  if h1 : off < W_in then
    Sum.inr ⟨H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + idx * W_in + off, by
      have hm := Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt hidx)
      rw [Nat.succ_mul] at hm; omega⟩
  else if h2 : off < W_in + W_wit then
    Sum.inl (Sum.inl (h, z, ⟨off - W_in, by omega⟩))
  else
    Sum.inl (Sum.inr (Sum.inl (0, h, z, ⟨off - W_in - W_wit, by
      have : off < u_init := Nat.mod_lt _ huPos; dsimp only [u_init] at this; omega⟩)))

private lemma gridInit_eval {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (checkInit : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool) → Bool)
    (N_init : TensorNet K (H * 2 ^ μ * (W_in + W_wit + W_st)))
    (hInitE : ∀ y : Fin (H * 2 ^ μ * (W_in + W_wit + W_st)) → Bool,
      N_init.eval y = ∏ idx : Fin (H * 2 ^ μ),
        let z : Fin (W_in + W_wit + W_st) → Bool := fun b => y ⟨idx.1 * (W_in + W_wit + W_st) + b.1, by
          have h1 := Nat.mul_le_mul_right (W_in + W_wit + W_st) (Nat.succ_le_of_lt idx.2)
          rw [Nat.succ_mul] at h1; omega⟩
        if checkInit (unpackInitIn W_in W_wit W_st z) (unpackInitWit W_in W_wit W_st z)
          (unpackInitSt W_in W_wit W_st z) = true then (1 : K) else 0)
    (x : Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rawRecv recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)
    (inArr : Fin H → Fin (2 ^ μ) → Fin W_in → Bool)
    (hInArr : ∀ h z b, inArr h z b =
      x ⟨H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
        have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
          have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩) :
    let a : ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
             (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) → Bool := fun iv =>
      match iv with
      | Sum.inl (h, z, b) => ω h z b
      | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
      | Sum.inr (Sum.inr (Sum.inl (ℓ', h, d, z, b))) => rawRecv ℓ' h d z b
      | Sum.inr (Sum.inr (Sum.inr (ℓ', h, d, z, b))) => recv ℓ' h d z b
    N_init.eval (fun p => Sum.elim a x (gridInitWire H μ L D_nbr W_in W_wit W_st W_out B_e p)) =
      ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0 := by
  intro a
  have h2μpos : 0 < 2 ^ μ := Nat.two_pow_pos μ
  let u_init := W_in + W_wit + W_st
  rw [hInitE, ← prod_fin_mul_eq H (2 ^ μ)]
  refine Finset.prod_congr rfl fun idx _ => ?_
  have hLt : ∀ b : Fin u_init, idx.1 * u_init + b.1 < H * 2 ^ μ * u_init := fun b => by
    have h1 := Nat.mul_le_mul_right u_init (Nat.succ_le_of_lt idx.2); rw [Nat.succ_mul] at h1; omega
  have hIn : unpackInitIn W_in W_wit W_st (fun b : Fin u_init => Sum.elim a x (gridInitWire H μ L D_nbr W_in W_wit W_st W_out B_e ⟨idx.1 * u_init + b.1, hLt b⟩)) =
      inArr ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; rw [hInArr]; dsimp only [unpackInitIn, gridInitWire]
    have hup : 0 < u_init := by have := b.2; dsimp only [u_init]; omega
    have hdiv : (idx.1 * u_init + b.1) / u_init = idx.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_init]; omega), add_zero]
    have hmod : (idx.1 * u_init + b.1) % u_init = b.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_init]; omega)]
    rw [dif_pos (by rw [hmod]; exact b.2)]
    dsimp only [Sum.elim]
    exact congrArg x (Fin.ext (by
      dsimp only; rw [hdiv, hmod]
      have hdm : idx.1 / 2 ^ μ * 2 ^ μ + idx.1 % 2 ^ μ = idx.1 := by rw [mul_comm]; exact Nat.div_add_mod idx.1 (2 ^ μ)
      rw [hdm]))
  have hWit : unpackInitWit W_in W_wit W_st (fun b : Fin u_init => Sum.elim a x (gridInitWire H μ L D_nbr W_in W_wit W_st W_out B_e ⟨idx.1 * u_init + b.1, hLt b⟩)) =
      ω ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; dsimp only [unpackInitWit, gridInitWire]
    have hup : 0 < u_init := by have := b.2; dsimp only [u_init]; omega
    have hdiv : (idx.1 * u_init + (W_in + b.1)) / u_init = idx.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_init]; omega), add_zero]
    have hmod : (idx.1 * u_init + (W_in + b.1)) % u_init = W_in + b.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_init]; omega)]
    rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
    dsimp only [Sum.elim, a]
    exact apply3_congr ω
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hmod]; omega))
  have hSt0 : unpackInitSt W_in W_wit W_st (fun b : Fin u_init => Sum.elim a x (gridInitWire H μ L D_nbr W_in W_wit W_st W_out B_e ⟨idx.1 * u_init + b.1, hLt b⟩)) =
      st 0 ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; dsimp only [unpackInitSt, gridInitWire]
    have hup : 0 < u_init := by have := b.2; dsimp only [u_init]; omega
    have hdiv : (idx.1 * u_init + (W_in + W_wit + b.1)) / u_init = idx.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_init]; omega), add_zero]
    have hmod : (idx.1 * u_init + (W_in + W_wit + b.1)) % u_init = W_in + W_wit + b.1 := by
      rw [mul_comm idx.1 u_init, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_init]; omega)]
    rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
    dsimp only [Sum.elim, a]
    exact apply3_congr (st 0)
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hmod]; omega))
  dsimp only; rw [hIn, hWit, hSt0]

private def gridStepWire
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ) (ℓ : Fin L)
    (p : Fin (H * 2 ^ μ * (W_st + D_nbr + D_nbr * W_st + W_st))) :
    ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
     (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) ⊕
    Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) :=
  let u_step := W_st + D_nbr + D_nbr * W_st + W_st
  have huPos : 0 < u_step := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (lt_of_lt_of_eq p.2 (by dsimp only [u_step] at h0; rw [h0, mul_zero]))
  let idx := p.1 / u_step
  let off := p.1 % u_step
  have hidx : idx < H * 2 ^ μ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (mul_comm _ _))
  let h : Fin H := ⟨idx / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
  let z : Fin (2 ^ μ) := ⟨idx % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩
  if h1 : off < W_st then
    Sum.inl (Sum.inr (Sum.inl (ℓ.castSucc, h, z, ⟨off, h1⟩)))
  else if h2 : off < W_st + D_nbr then
    let d : Fin D_nbr := ⟨off - W_st, by omega⟩
    Sum.inr ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ), by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0)
      rw [Nat.succ_mul] at hm; omega⟩
  else if h3 : off < W_st + D_nbr + D_nbr * W_st then
    let rem := off - W_st - D_nbr
    have hrem : rem < D_nbr * W_st := by omega
    have hWpos : 0 < W_st := Nat.pos_of_ne_zero fun h0' => by
      rw [h0', mul_zero] at hrem; exact Nat.not_lt_zero _ hrem
    Sum.inl (Sum.inr (Sum.inr (Sum.inr (ℓ, h,
      ⟨rem / W_st, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hrem (mul_comm _ _))⟩,
      z, ⟨rem % W_st, Nat.mod_lt _ hWpos⟩))))
  else
    Sum.inl (Sum.inr (Sum.inl (ℓ.succ, h, z, ⟨off - W_st - D_nbr - D_nbr * W_st, by
      have : off < u_step := Nat.mod_lt _ huPos; dsimp only [u_step] at this; omega⟩)))

private lemma gridStep_eval {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (checkStep : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
      (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool) → Bool)
    (ℓ : Fin L)
    (N_s : TensorNet K (H * 2 ^ μ * (W_st + D_nbr + D_nbr * W_st + W_st)))
    (hStepE : ∀ y : Fin (H * 2 ^ μ * (W_st + D_nbr + D_nbr * W_st + W_st)) → Bool,
      N_s.eval y = ∏ idx : Fin (H * 2 ^ μ),
        let u := W_st + D_nbr + D_nbr * W_st + W_st
        let z : Fin u → Bool := fun b => y ⟨idx.1 * u + b.1, by
          have h1 := Nat.mul_le_mul_right u (Nat.succ_le_of_lt idx.2); rw [Nat.succ_mul] at h1
          dsimp only [u] at h1 ⊢; omega⟩
        if checkStep ℓ (unpackStepCur D_nbr W_st z) (unpackStepAct D_nbr W_st z)
          (unpackStepRecv D_nbr W_st z) (unpackStepNxt D_nbr W_st z) = true then (1 : K) else 0)
    (x : Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rawRecv recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)
    (actIn : Fin H → Fin D_nbr → Bool)
    (hActIn : ∀ h d, actIn h d = x ⟨H * D_nbr * (1 + B_e) + (h.1 * D_nbr + d.1) * (1 + B_e + μ), by
      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
      have hm := Nat.mul_le_mul_right (1 + B_e + μ) (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩) :
    let a : ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
             (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) → Bool := fun iv =>
      match iv with
      | Sum.inl (h, z, b) => ω h z b
      | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
      | Sum.inr (Sum.inr (Sum.inl (ℓ', h, d, z, b))) => rawRecv ℓ' h d z b
      | Sum.inr (Sum.inr (Sum.inr (ℓ', h, d, z, b))) => recv ℓ' h d z b
    N_s.eval (fun p => Sum.elim a x (gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ p)) =
      ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if checkStep ℓ (st ℓ.castSucc h z) (actIn h) (fun d => recv ℓ h d z) (st ℓ.succ h z) = true
        then (1 : K) else 0 := by
  intro a
  have h2μpos : 0 < 2 ^ μ := Nat.two_pow_pos μ
  let u_step := W_st + D_nbr + D_nbr * W_st + W_st
  rw [hStepE, ← prod_fin_mul_eq H (2 ^ μ)]
  refine Finset.prod_congr rfl fun idx _ => ?_
  have hLt : ∀ b : Fin u_step, idx.1 * u_step + b.1 < H * 2 ^ μ * u_step := fun b => by
    have h1 := Nat.mul_le_mul_right u_step (Nat.succ_le_of_lt idx.2); rw [Nat.succ_mul] at h1; omega
  have hCur : unpackStepCur D_nbr W_st (fun b : Fin u_step => Sum.elim a x (gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ ⟨idx.1 * u_step + b.1, hLt b⟩)) =
      st ℓ.castSucc ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; dsimp only [unpackStepCur, gridStepWire]
    have hup : 0 < u_step := by have := b.2; dsimp only [u_step]; omega
    have hdiv : (idx.1 * u_step + b.1) / u_step = idx.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_step]; omega), add_zero]
    have hmod : (idx.1 * u_step + b.1) % u_step = b.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_step]; omega)]
    rw [dif_pos (by rw [hmod]; exact b.2)]
    dsimp only [Sum.elim, a]
    exact apply3_congr (st ℓ.castSucc)
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hmod]))
  have hAct : unpackStepAct D_nbr W_st (fun b : Fin u_step => Sum.elim a x (gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ ⟨idx.1 * u_step + b.1, hLt b⟩)) =
      actIn ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩ := by
    funext d; rw [hActIn]; dsimp only [unpackStepAct, gridStepWire]
    have hup : 0 < u_step := by have := d.2; dsimp only [u_step]; omega
    have hdiv : (idx.1 * u_step + (W_st + d.1)) / u_step = idx.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := d.2; dsimp only [u_step]; omega), add_zero]
    have hmod : (idx.1 * u_step + (W_st + d.1)) % u_step = W_st + d.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := d.2; dsimp only [u_step]; omega)]
    rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
    have hsub : (idx.1 * u_step + (W_st + d.1)) % u_step - W_st = d.1 := by rw [hmod]; omega
    dsimp only [Sum.elim]
    exact congrArg x (Fin.ext (by dsimp only; rw [hdiv, hsub]))
  have hRec : unpackStepRecv D_nbr W_st (fun b : Fin u_step => Sum.elim a x (gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ ⟨idx.1 * u_step + b.1, hLt b⟩)) =
      fun d => recv ℓ ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩ d
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext d b; dsimp only [unpackStepRecv, gridStepWire]
    have h1 := Nat.mul_le_mul_right W_st (Nat.succ_le_of_lt d.2); rw [Nat.succ_mul] at h1
    have hup : 0 < u_step := by have := b.2; dsimp only [u_step]; omega
    have hWpos : 0 < W_st := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
    have hdiv : (idx.1 * u_step + (W_st + D_nbr + d.1 * W_st + b.1)) / u_step = idx.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_step]; omega), add_zero]
    have hmod : (idx.1 * u_step + (W_st + D_nbr + d.1 * W_st + b.1)) % u_step = W_st + D_nbr + d.1 * W_st + b.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_step]; omega)]
    rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
    have hsub : (idx.1 * u_step + (W_st + D_nbr + d.1 * W_st + b.1)) % u_step - W_st - D_nbr = d.1 * W_st + b.1 := by
      rw [hmod]; omega
    have hd2 : ((idx.1 * u_step + (W_st + D_nbr + d.1 * W_st + b.1)) % u_step - W_st - D_nbr) / W_st = d.1 := by
      rw [hsub, mul_comm d.1 W_st, Nat.mul_add_div hWpos, Nat.div_eq_of_lt b.2, add_zero]
    have hm2 : ((idx.1 * u_step + (W_st + D_nbr + d.1 * W_st + b.1)) % u_step - W_st - D_nbr) % W_st = b.1 := by
      rw [hsub, mul_comm d.1 W_st, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
    dsimp only [Sum.elim, a]
    exact apply4_congr (recv ℓ)
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; exact hd2))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; exact hm2))
  have hNxt : unpackStepNxt D_nbr W_st (fun b : Fin u_step => Sum.elim a x (gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ ⟨idx.1 * u_step + b.1, hLt b⟩)) =
      st ℓ.succ ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; dsimp only [unpackStepNxt, gridStepWire]
    have hup : 0 < u_step := by have := b.2; dsimp only [u_step]; omega
    have hdiv : (idx.1 * u_step + (W_st + D_nbr + D_nbr * W_st + b.1)) / u_step = idx.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_step]; omega), add_zero]
    have hmod : (idx.1 * u_step + (W_st + D_nbr + D_nbr * W_st + b.1)) % u_step = W_st + D_nbr + D_nbr * W_st + b.1 := by
      rw [mul_comm idx.1 u_step, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_step]; omega)]
    rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
    dsimp only [Sum.elim, a]
    exact apply3_congr (st ℓ.succ)
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hmod]; omega))
  dsimp only; rw [hCur, hAct, hRec, hNxt]

private def gridOutWire
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (p : Fin (H * 2 ^ μ * (W_st + W_out))) :
    ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
     (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
     (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) ⊕
    Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) :=
  let u_out := W_st + W_out
  have huPos : 0 < u_out := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (lt_of_lt_of_eq p.2 (by dsimp only [u_out] at h0; rw [h0, mul_zero]))
  let idx := p.1 / u_out
  let off := p.1 % u_out
  have hidx : idx < H * 2 ^ μ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (mul_comm _ _))
  let h : Fin H := ⟨idx / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
  let z : Fin (2 ^ μ) := ⟨idx % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩
  if h1 : off < W_st then
    Sum.inl (Sum.inr (Sum.inl (Fin.last L, h, z, ⟨off, h1⟩)))
  else
    Sum.inr ⟨H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + idx * W_out + (off - W_st), by
      have hm := Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt hidx)
      have hoff : off < u_out := Nat.mod_lt _ huPos
      rw [Nat.succ_mul] at hm; dsimp only [u_out] at hoff; omega⟩

private lemma gridOut_eval {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out B_e : ℕ)
    (checkOut : (Fin W_st → Bool) → (Fin W_out → Bool) → Bool)
    (N_out : TensorNet K (H * 2 ^ μ * (W_st + W_out)))
    (hOutE : ∀ y : Fin (H * 2 ^ μ * (W_st + W_out)) → Bool,
      N_out.eval y = ∏ idx : Fin (H * 2 ^ μ),
        let z : Fin (W_st + W_out) → Bool := fun b => y ⟨idx.1 * (W_st + W_out) + b.1, by
          have h1 := Nat.mul_le_mul_right (W_st + W_out) (Nat.succ_le_of_lt idx.2); rw [Nat.succ_mul] at h1; omega⟩
        if checkOut (unpackOutSt W_st W_out z) (unpackOutArr W_st W_out z) = true then (1 : K) else 0)
    (x : Fin (H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + H * 2 ^ μ * W_out) → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
    (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool)
    (rawRecv recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)
    (outArr : Fin H → Fin (2 ^ μ) → Fin W_out → Bool)
    (hOutArr : ∀ h z b, outArr h z b =
      x ⟨H * D_nbr * (1 + B_e) + H * D_nbr * (1 + B_e + μ) + H * 2 ^ μ * W_in + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
        have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
          have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
        have hm := Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0); rw [Nat.succ_mul] at hm; omega⟩) :
    let a : ((Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
             (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
             (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)) → Bool := fun iv =>
      match iv with
      | Sum.inl (h, z, b) => ω h z b
      | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
      | Sum.inr (Sum.inr (Sum.inl (ℓ', h, d, z, b))) => rawRecv ℓ' h d z b
      | Sum.inr (Sum.inr (Sum.inr (ℓ', h, d, z, b))) => recv ℓ' h d z b
    N_out.eval (fun p => Sum.elim a x (gridOutWire H μ L D_nbr W_in W_wit W_st W_out B_e p)) =
      ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0 := by
  intro a
  have h2μpos : 0 < 2 ^ μ := Nat.two_pow_pos μ
  let u_out := W_st + W_out
  rw [hOutE, ← prod_fin_mul_eq H (2 ^ μ)]
  refine Finset.prod_congr rfl fun idx _ => ?_
  have hLt : ∀ b : Fin u_out, idx.1 * u_out + b.1 < H * 2 ^ μ * u_out := fun b => by
    have h1 := Nat.mul_le_mul_right u_out (Nat.succ_le_of_lt idx.2); rw [Nat.succ_mul] at h1; omega
  have hStL : unpackOutSt W_st W_out (fun b : Fin u_out => Sum.elim a x (gridOutWire H μ L D_nbr W_in W_wit W_st W_out B_e ⟨idx.1 * u_out + b.1, hLt b⟩)) =
      st (Fin.last L) ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; dsimp only [unpackOutSt, gridOutWire]
    have hup : 0 < u_out := by have := b.2; dsimp only [u_out]; omega
    have hdiv : (idx.1 * u_out + b.1) / u_out = idx.1 := by
      rw [mul_comm idx.1 u_out, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_out]; omega), add_zero]
    have hmod : (idx.1 * u_out + b.1) % u_out = b.1 := by
      rw [mul_comm idx.1 u_out, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_out]; omega)]
    rw [dif_pos (by rw [hmod]; exact b.2)]
    dsimp only [Sum.elim, a]
    exact apply3_congr (st (Fin.last L))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hdiv]))
      (Fin.ext (by dsimp only; rw [hmod]))
  have hOutA : unpackOutArr W_st W_out (fun b : Fin u_out => Sum.elim a x (gridOutWire H μ L D_nbr W_in W_wit W_st W_out B_e ⟨idx.1 * u_out + b.1, hLt b⟩)) =
      outArr ⟨idx.1 / 2 ^ μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩
        ⟨idx.1 % 2 ^ μ, Nat.mod_lt _ h2μpos⟩ := by
    funext b; rw [hOutArr]; dsimp only [unpackOutArr, gridOutWire]
    have hup : 0 < u_out := by have := b.2; dsimp only [u_out]; omega
    have hdiv : (idx.1 * u_out + (W_st + b.1)) / u_out = idx.1 := by
      rw [mul_comm idx.1 u_out, Nat.mul_add_div hup, Nat.div_eq_of_lt (by have := b.2; dsimp only [u_out]; omega), add_zero]
    have hmod : (idx.1 * u_out + (W_st + b.1)) % u_out = W_st + b.1 := by
      rw [mul_comm idx.1 u_out, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := b.2; dsimp only [u_out]; omega)]
    rw [dif_neg (by rw [hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg x (Fin.ext (by
      dsimp only; rw [hdiv, hmod]
      have hdm : idx.1 / 2 ^ μ * 2 ^ μ + idx.1 % 2 ^ μ = idx.1 := by rw [mul_comm]; exact Nat.div_add_mod idx.1 (2 ^ μ)
      rw [hdm]; omega))
  dsimp only; rw [hStL, hOutA]

/-! ## Section 5: Part 1 — General `L`-Layer Witness-Grid Verifier (`witnessGridVerify_exists`) -/

private lemma witnessGridVerify_exists
    (k : Type) [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
      ∀ (K : Type) [Field K], (k →+* K) →
        ∀ (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
          (∀ (N_src N_dst w : ℕ),
            let M : ℕ := max 1 (max N_src N_dst)
            let h_c : ℕ := max 1 (Nat.clog 2 M)
            h_c ^ a ≤ w + 1 →
            let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
              let act_out (i : Fin N_src) : Bool :=
                input ⟨i.1 * (w + 1), by
                  have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                  have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at this; omega⟩
              let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
                input ⟨i.1 * (w + 1) + 1 + b.1, by
                  have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                  have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at this; omega⟩
              let act_in (j : Fin N_dst) : Bool :=
                input ⟨(N_src + j.1) * (w + 1), by
                  have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at this; omega⟩
              let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
                input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                  have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at this; omega⟩
              @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                  ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
            (netVol K activeBijFun : ℝ) ≤
              C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
          ∀ (H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c : ℕ),
            1 ≤ L → 1 ≤ w_chk →
            let L_msg : ℕ := 2 ^ μ * W_st
            let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
            K_chk ≤ 2 ^ B_c →
            let N_chk : ℕ := H * D_nbr * K_chk
            let M_st : ℕ := max 1 N_chk
            let h_st : ℕ := max 1 (Nat.clog 2 M_st)
            h_st ^ a ≤ B_e + B_c + w_chk + 1 →
            ∀ (checkInit : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool) → Bool)
              (checkStep : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
                (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool) → Bool)
              (checkOut : (Fin W_st → Bool) → (Fin W_out → Bool) → Bool),
              let outSlotW : ℕ := 1 + B_e
              let inSlotW : ℕ := 1 + B_e + μ
              let topoOutW : ℕ := H * D_nbr * outSlotW
              let topoInW : ℕ := H * D_nbr * inSlotW
              let inArrW : ℕ := H * 2 ^ μ * W_in
              let outArrW : ℕ := H * 2 ^ μ * W_out
              let totIn : ℕ := topoOutW + topoInW + inArrW + outArrW
              let M_tot : ℕ := H * 2 ^ μ
              let u_init : ℕ := W_in + W_wit + W_st
              let u_step : ℕ := W_st + D_nbr + D_nbr * W_st + W_st
              let u_out : ℕ := W_st + W_out
              ∃ N : TensorNet K totIn,
                (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                (∀ x : Fin totIn → Bool,
                  let actOut (h : Fin H) (d : Fin D_nbr) : Bool :=
                    x ⟨(h.1 * D_nbr + d.1) * outSlotW, by
                      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                        rw [Nat.succ_mul] at this; omega
                      have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                        Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                  let eidOut (h : Fin H) (d : Fin D_nbr) : ℕ :=
                    bitsToNat fun b : Fin B_e =>
                      x ⟨(h.1 * D_nbr + d.1) * outSlotW + 1 + b.1, by
                        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                          rw [Nat.succ_mul] at this; omega
                        have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                          Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                  let actIn (h : Fin H) (d : Fin D_nbr) : Bool :=
                    x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
                      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                        rw [Nat.succ_mul] at this; omega
                      have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                        Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                  let eidIn (h : Fin H) (d : Fin D_nbr) : ℕ :=
                    bitsToNat fun b : Fin B_e =>
                      x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + b.1, by
                        have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                          have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                          rw [Nat.succ_mul] at this; omega
                        have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                          Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                  let shiftIn (h : Fin H) (d : Fin D_nbr) : Fin μ → Bool := fun j =>
                    x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + B_e + j.1, by
                      have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                        have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                        rw [Nat.succ_mul] at this; omega
                      have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                        Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                  let inArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_in) : Bool :=
                    x ⟨topoOutW + topoInW + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
                      have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                        have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                        rw [Nat.succ_mul] at this; omega
                      have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_in ≤ H * 2 ^ μ * W_in :=
                        Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inArrW] at h1 ⊢; omega⟩
                  let outArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_out) : Bool :=
                    x ⟨topoOutW + topoInW + inArrW + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
                      have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                        have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                        rw [Nat.succ_mul] at this; omega
                      have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_out ≤ H * 2 ^ μ * W_out :=
                        Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, outArrW] at h1 ⊢; omega⟩
                  (∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
                    eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                  (∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
                    eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                  N.eval x =
                    if hTopo :
                        (∀ h d, actOut h d = true →
                          ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
                        (∀ h' d', actIn h' d' = true →
                          ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
                      ∑ ω : Fin H → Fin (2 ^ μ) → (Fin W_wit → Bool),
                        ∑ st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool),
                          (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                            if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
                          (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                            let recv (d : Fin D_nbr) : Fin W_st → Bool :=
                              if ha : actIn h d = true then
                                let hSrc := Classical.choose (hTopo.2 h d ha)
                                let zShift : Fin (2 ^ μ) :=
                                  ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                                    Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                                st ℓ.castSucc hSrc zShift
                              else fun _ => false
                            if checkStep ℓ (st ℓ.castSucc h z) (actIn h) recv (st ℓ.succ h z) = true
                            then (1 : K) else 0) *
                          (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                            if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)
                    else 0) ∧
                (N.size : ℝ) ≤
                  (cLgv : ℝ) * (
                    C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                            (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                            ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
                    ((M_tot * (u_init + L * u_step + u_out) +
                      2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
                      L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
                      L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
                      totIn + L + 1 : ℕ) : ℝ) +
                    (L : ℝ) * C_rt * (M_st : ℝ) *
                      ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  have hBvSpec := Classical.choose_spec SimpleOmega94.compression_batched_verify
  obtain ⟨κ, C_lk, hκ0, hκ1, hClk, hBatch⟩ := hBvSpec.2.1 k hWide
  refine ⟨κ, C_lk, hκ0, hκ1, hClk, ?_⟩
  intro K _ ι a C_rt ζ ha hCrt hζ hBij H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c
    hL hw L_msg K_chk hBc N_chk M_st h_st hWideRt checkInit checkStep checkOut
    outSlotW inSlotW topoOutW topoInW inArrW outArrW totIn M_tot u_init u_step u_out
  have hNonnegRhs : (0 : ℝ) ≤
      C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
              (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
              ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
      (L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ := by
    have h1 : (0 : ℝ) ≤ ((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have h2 : (0 : ℝ) ≤ (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by positivity) _)
    have h3 : (0 : ℝ) ≤ ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have h4 : (0 : ℝ) ≤ (L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hCrt)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h5 := mul_nonneg (le_of_lt hClk) (add_nonneg (add_nonneg h1 h2) h3)
    linarith
  have hConstSize : ∀ val : K, ((constTrivNet totIn val).size : ℝ) ≤
      (cLgv : ℝ) * (
        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
        ((M_tot * (u_init + L * u_step + u_out) +
          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
          totIn + L + 1 : ℕ) : ℝ) +
        (L : ℝ) * C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := fun val => by
    rw [constTrivNet_size]
    have hc1 : (1 : ℝ) ≤ (cLgv : ℝ) := by
      exact_mod_cast (show 1 ≤ cLgv by rw [show cLgv = 60 * cBv + 60 from rfl]; omega)
    have hnat : ((1 + totIn : ℕ) : ℝ) ≤
        ((M_tot * (u_init + L * u_step + u_out) +
          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
          totIn + L + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 + totIn ≤ _ by omega)
    nlinarith
  -- Case 1: `H = 0`
  by_cases hH0 : H = 0
  · subst hH0
    refine ⟨constTrivNet totIn 1, constTrivNet_triv totIn 1, fun x => ?_, hConstSize 1⟩
    intro actOut eidOut actIn eidIn shiftIn inArr outArr _ _
    rw [constTrivNet_eval]
    have hT : (∀ h : Fin 0, ∀ d, actOut h d = true →
          ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
        (∀ h' : Fin 0, ∀ d', actIn h' d' = true →
          ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') := ⟨fun h => h.elim0, fun h' => h'.elim0⟩
    rw [dif_pos hT]
    have hU1 : Unique (Fin 0 → Fin (2 ^ μ) → Fin W_wit → Bool) := inferInstance
    have hU2 : Unique (Fin (L + 1) → Fin 0 → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
    simp
  have hHpos : 0 < H := Nat.pos_of_ne_zero hH0
  have h2μpos : 0 < 2 ^ μ := Nat.two_pow_pos μ
  -- Case 2: Any of `checkInit`, `checkStep ℓ`, `checkOut` is identically `false`
  by_cases hSat :
      (∃ a w s, checkInit a w s = true) ∧
      (∀ ℓ : Fin L, ∃ s act r s', checkStep ℓ s act r s' = true) ∧
      (∃ s o, checkOut s o = true)
  · -- Main satisfiable case: instantiate all sub-networks from `compression_batched_verify`
    rcases hSat with ⟨⟨a0, w0, s0, hInitSat⟩, hStepSat, ⟨so0, o0, hOutSat⟩⟩
    let fInit (z : Fin u_init → Bool) : K :=
      if checkInit (unpackInitIn W_in W_wit W_st z) (unpackInitWit W_in W_wit W_st z)
        (unpackInitSt W_in W_wit W_st z) = true then 1 else 0
    have hInitEx : ∃ z₀, fInit z₀ = 1 :=
      ⟨packInit W_in W_wit W_st a0 w0 s0, by
        dsimp only [fInit]
        rw [(unpack_packInit W_in W_wit W_st a0 w0 s0).1,
            (unpack_packInit W_in W_wit W_st a0 w0 s0).2.1,
            (unpack_packInit W_in W_wit W_st a0 w0 s0).2.2, if_pos hInitSat]⟩
    obtain ⟨N_init, hInitT, hInitE, hInitS⟩ := hBatch K ι M_tot u_init fInit hInitEx
    rw [show Classical.choose SimpleOmega94.compression_batched_verify = cBv from rfl] at hInitS
    let fStep (ℓ : Fin L) (z : Fin u_step → Bool) : K :=
      if checkStep ℓ (unpackStepCur D_nbr W_st z) (unpackStepAct D_nbr W_st z)
        (unpackStepRecv D_nbr W_st z) (unpackStepNxt D_nbr W_st z) = true then 1 else 0
    have hStepNet : ∀ ℓ : Fin L,
        ∃ N_s : TensorNet K (M_tot * u_step),
          (∀ v : Fin N_s.numVerts, N_s.deg v ≤ 3) ∧
          (∀ y : Fin (M_tot * u_step) → Bool,
            N_s.eval y = ∏ idx : Fin M_tot, fStep ℓ (fun b : Fin u_step =>
              y ⟨idx.1 * u_step + b.1, by
                have h1 := Nat.mul_le_mul_right u_step (Nat.succ_le_of_lt idx.2)
                rw [Nat.succ_mul] at h1; omega⟩)) ∧
          (N_s.size : ℝ) ≤
            (cBv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
            (cBv : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ) := fun ℓ => by
      obtain ⟨s1, act1, r1, s2, hSatL⟩ := hStepSat ℓ
      have hEx : ∃ z₀, fStep ℓ z₀ = 1 :=
        ⟨packStep D_nbr W_st s1 act1 r1 s2, by
          dsimp only [fStep]
          rw [(unpack_packStep D_nbr W_st s1 act1 r1 s2).1,
              (unpack_packStep D_nbr W_st s1 act1 r1 s2).2.1,
              (unpack_packStep D_nbr W_st s1 act1 r1 s2).2.2.1,
              (unpack_packStep D_nbr W_st s1 act1 r1 s2).2.2.2, if_pos hSatL]⟩
      obtain ⟨N_s, hT, hE, hS⟩ := hBatch K ι M_tot u_step (fStep ℓ) hEx
      rw [show Classical.choose SimpleOmega94.compression_batched_verify = cBv from rfl] at hS
      exact ⟨N_s, hT, hE, hS⟩
    let N_step (ℓ : Fin L) := Classical.choose (hStepNet ℓ)
    let fOut (z : Fin u_out → Bool) : K :=
      if checkOut (unpackOutSt W_st W_out z) (unpackOutArr W_st W_out z) = true then 1 else 0
    have hOutEx : ∃ z₀, fOut z₀ = 1 :=
      ⟨packOut W_st W_out so0 o0, by
        dsimp only [fOut]
        rw [(unpack_packOut W_st W_out so0 o0).1, (unpack_packOut W_st W_out so0 o0).2, if_pos hOutSat]⟩
    obtain ⟨N_out, hOutT, hOutE, hOutS⟩ := hBatch K ι M_tot u_out fOut hOutEx
    rw [show Classical.choose SimpleOmega94.compression_batched_verify = cBv from rfl] at hOutS
    obtain ⟨N_xor, hXorT, hXorE, hXorS⟩ := hBvSpec.2.2.1 K μ W_st
    rw [show Classical.choose SimpleOmega94.compression_batched_verify = cBv from rfl] at hXorS
    have hWideRt' : (max 1 (Nat.clog 2 (max 1 (max (H * D_nbr * K_chk) (H * D_nbr * K_chk))))) ^ a ≤
        B_e + B_c + w_chk + 1 := by
      simpa [max_self, N_chk, M_st, h_st] using hWideRt
    obtain ⟨N_rt, hRtT, hRtE, hRtS⟩ := hBvSpec.2.2.2 K a C_rt ζ ha hCrt hζ hBij
      H H D_nbr D_nbr L_msg w_chk B_e B_c hw hBc hWideRt'
    rw [show Classical.choose SimpleOmega94.compression_batched_verify = cBv from rfl] at hRtS
    simp only [max_self] at hRtS
    -- Internal variables & modules
    let IntVar :=
      (Fin H × Fin (2 ^ μ) × Fin W_wit) ⊕
      (Fin (L + 1) × Fin H × Fin (2 ^ μ) × Fin W_st) ⊕
      (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st) ⊕
      (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)
    let Mod :=
      Unit ⊕ Fin L ⊕ Unit ⊕ Fin L ⊕
      (Fin L × Fin H × Fin D_nbr) ⊕
      (Fin L × Fin H × Fin D_nbr × Fin (2 ^ μ) × Fin W_st)
    let rtRecW : ℕ := 1 + B_e + L_msg
    let rtTotW : ℕ := H * D_nbr * rtRecW + H * D_nbr * rtRecW
    let xorTotW : ℕ := μ + 2 ^ μ * W_st + 2 ^ μ * W_st
    let zeroPinGate : TensorNet K 2 := singleVertNet 2 (fun z => if z 0 = false → z 1 = false then 1 else 0)
    let arity : Mod → ℕ
      | Sum.inl () => M_tot * u_init
      | Sum.inr (Sum.inl _) => M_tot * u_step
      | Sum.inr (Sum.inr (Sum.inl ())) => M_tot * u_out
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => rtTotW
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => xorTotW
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 2
    let net : ∀ m : Mod, TensorNet K (arity m)
      | Sum.inl () => N_init
      | Sum.inr (Sum.inl ℓ) => N_step ℓ
      | Sum.inr (Sum.inr (Sum.inl ())) => N_out
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => N_rt
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => N_xor
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => zeroPinGate
    have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
      rcases m with ⟨⟩ | ℓ | ⟨⟩ | _ | _ | _
      · exact hInitT
      · exact (Classical.choose_spec (hStepNet ℓ)).1
      · exact hOutT
      · exact hRtT
      · exact hXorT
      · exact singleVertNet_triv 2 (by omega) _
    let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin totIn
      | Sum.inl () => gridInitWire H μ L D_nbr W_in W_wit W_st W_out B_e
      | Sum.inr (Sum.inl ℓ) => gridStepWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ
      | Sum.inr (Sum.inr (Sum.inl ())) => gridOutWire H μ L D_nbr W_in W_wit W_st W_out B_e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ))) =>
          gridRtWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d))))) =>
          gridXorWire H μ L D_nbr W_in W_wit W_st W_out B_e ℓ h d
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b))))) => fun p =>
          match p with
          | ⟨0, _⟩ => Sum.inr ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
              have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; omega
              have hm := Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
              rw [Nat.succ_mul] at hm; dsimp only [totIn, topoInW, inSlotW] at hm ⊢; omega⟩
          | ⟨1, _⟩ => Sum.inl (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d, z, b))))
    obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
    refine ⟨N, hNT, fun x => ?_, ?_⟩
    · intro actOut eidOut actIn eidIn shiftIn inArr outArr hOutInj hInInj
      rw [hNE x]
      -- Equivalence splitting `IntVar → Bool` into `(ω, st, rawRecv, recv)`
      let eAss :
          ((Fin H → Fin (2 ^ μ) → Fin W_wit → Bool) ×
           (Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool) ×
           (Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool) ×
           (Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool)) ≃ (IntVar → Bool) :=
        { toFun := fun ⟨ω, st, rawRecv, recv⟩ iv =>
            match iv with
            | Sum.inl (h, z, b) => ω h z b
            | Sum.inr (Sum.inl (t, h, z, b)) => st t h z b
            | Sum.inr (Sum.inr (Sum.inl (ℓ, h, d, z, b))) => rawRecv ℓ h d z b
            | Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b))) => recv ℓ h d z b
          invFun := fun a =>
            (fun h z b => a (Sum.inl (h, z, b)),
             fun t h z b => a (Sum.inr (Sum.inl (t, h, z, b))),
             fun ℓ h d z b => a (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d, z, b)))),
             fun ℓ h d z b => a (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b)))))
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun a => funext fun iv => by
            rcases iv with ⟨h, z, b⟩ | ⟨t, h, z, b⟩ | ⟨ℓ, h, d, z, b⟩ | ⟨ℓ, h, d, z, b⟩ <;> rfl }
      let _ : Fintype (Fin (2 ^ μ) → Fin W_wit → Bool) := inferInstance
      let _ : Fintype (Fin H → Fin (2 ^ μ) → Fin W_wit → Bool) := inferInstance
      let _ : Fintype (Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      let _ : Fintype (Fin H → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      let _ : Fintype (Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      let _ : Fintype (Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      let _ : Fintype (Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      let _ : Fintype (Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool) := inferInstance
      rw [← Equiv.sum_comp eAss]
      simp only [Fintype.sum_prod_type]
      have hTerm : ∀ ω st rawRecv recv,
          (∏ m : Mod, (net m).eval (fun p => Sum.elim (eAss (ω, st, rawRecv, recv)) x (wire m p))) =
          ((∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkStep ℓ (st ℓ.castSucc h z) (actIn h) (fun d => recv ℓ h d z) (st ℓ.succ h z) = true
              then (1 : K) else 0) *
            (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)) *
          (∏ ℓ : Fin L,
            if (∀ h d, actOut h d = true →
                  ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                    rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
               (∀ h' d', actIn h' d' = true →
                  ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                    st ℓ.castSucc h = rawRecv ℓ h' d')
            then (1 : K) else 0) *
          (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
            if actIn h d = false → rawRecv ℓ h d z b = false then (1 : K) else 0) *
          (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
            if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
                recv ℓ h d z b =
                  rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                    Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
            then (1 : K) else 0) := by
        intro ω st rawRecv recv
        let a := eAss (ω, st, rawRecv, recv)
        change (∏ m : Mod, (net m).eval (fun p => Sum.elim a x (wire m p))) = _
        have hModSplit : (∏ m : Mod, (net m).eval (fun p => Sum.elim a x (wire m p))) =
            ((net (Sum.inl ())).eval (fun p => Sum.elim a x (wire (Sum.inl ()) p)) *
             (∏ ℓ : Fin L, (net (Sum.inr (Sum.inl ℓ))).eval (fun p => Sum.elim a x (wire (Sum.inr (Sum.inl ℓ)) p))) *
             (net (Sum.inr (Sum.inr (Sum.inl ())))).eval (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inl ()))) p))) *
            (∏ ℓ : Fin L, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ))))).eval
              (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ)))) p))) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
              (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b))))))).eval
                (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b)))))) p))) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
              (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d))))))).eval
                (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d)))))) p))) := by
          simp only [Mod, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
          ring
        rw [hModSplit]
        -- 1. Init check
        have hE1 : (net (Sum.inl ())).eval (fun p => Sum.elim a x (wire (Sum.inl ()) p)) =
            ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0 :=
          gridInit_eval H μ L D_nbr W_in W_wit W_st W_out B_e checkInit N_init hInitE x ω st rawRecv recv
            inArr (fun _ _ _ => rfl)
        -- 2. Step checks
        have hE2 : (∏ ℓ : Fin L, (net (Sum.inr (Sum.inl ℓ))).eval (fun p => Sum.elim a x (wire (Sum.inr (Sum.inl ℓ)) p))) =
            ∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkStep ℓ (st ℓ.castSucc h z) (actIn h) (fun d => recv ℓ h d z) (st ℓ.succ h z) = true
              then (1 : K) else 0 :=
          Finset.prod_congr rfl fun ℓ _ =>
            gridStep_eval H μ L D_nbr W_in W_wit W_st W_out B_e checkStep ℓ (N_step ℓ)
              (Classical.choose_spec (hStepNet ℓ)).2.1 x ω st rawRecv recv actIn (fun _ _ => rfl)
        -- 3. Out check
        have hE3 : (net (Sum.inr (Sum.inr (Sum.inl ())))).eval (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inl ()))) p)) =
            ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0 :=
          gridOut_eval H μ L D_nbr W_in W_wit W_st W_out B_e checkOut N_out hOutE x ω st rawRecv recv
            outArr (fun _ _ _ => rfl)
        -- 4. Route checks
        have hE4 : (∏ ℓ : Fin L, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ))))).eval
              (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ)))) p))) =
            ∏ ℓ : Fin L,
              if (∀ h d, actOut h d = true →
                    ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                      rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
                 (∀ h' d', actIn h' d' = true →
                    ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                      st ℓ.castSucc h = rawRecv ℓ h' d')
              then (1 : K) else 0 :=
          Finset.prod_congr rfl fun ℓ _ =>
            gridRt_eval H μ L D_nbr W_in W_wit W_st W_out B_e N_rt hRtE x ω st rawRecv recv
              actOut eidOut actIn eidIn (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              hOutInj hInInj ℓ
        -- 5. Zero-pin gates
        have hE5 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
              (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b))))))).eval
                (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b)))))) p))) =
            ∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
              if actIn h d = false → rawRecv ℓ h d z b = false then (1 : K) else 0 := by
          refine Finset.prod_congr rfl fun ℓ _ => Finset.prod_congr rfl fun h _ =>
            Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun z _ =>
              Finset.prod_congr rfl fun b _ => ?_
          dsimp only [net, zeroPinGate]; rw [singleVertNet_eval]; rfl
        -- 6. XOR butterfly checks
        have hE6 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
              (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d))))))).eval
                (fun p => Sum.elim a x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d)))))) p))) =
            ∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
              if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
                  recv ℓ h d z b =
                    rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                      Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
              then (1 : K) else 0 :=
          Finset.prod_congr rfl fun ℓ _ => Finset.prod_congr rfl fun h _ =>
            Finset.prod_congr rfl fun d _ =>
              gridXor_eval H μ L D_nbr W_in W_wit W_st W_out B_e N_xor hXorE x ω st rawRecv recv
                shiftIn (fun _ _ _ => rfl) ℓ h d
        rw [hE1, hE2, hE3, hE4, hE5, hE6]
      rw [Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun st _ =>
        Finset.sum_congr rfl fun rawRecv _ => Finset.sum_congr rfl fun recv _ => hTerm ω st rawRecv recv]
      have hCol : ∀ (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool)
            (st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool),
          (∑ rawRecv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool,
           ∑ recv : Fin L → Fin H → Fin D_nbr → Fin (2 ^ μ) → Fin W_st → Bool,
            ((∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
              (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                if checkStep ℓ (st ℓ.castSucc h z) (actIn h) (fun d => recv ℓ h d z) (st ℓ.succ h z) = true
                then (1 : K) else 0) *
              (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)) *
            (∏ ℓ : Fin L,
              if (∀ h d, actOut h d = true →
                    ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d ∧
                      rawRecv ℓ h' d' = st ℓ.castSucc h) ∧
                 (∀ h' d', actIn h' d' = true →
                    ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d' ∧
                      st ℓ.castSucc h = rawRecv ℓ h' d')
              then (1 : K) else 0) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr, ∏ z : Fin (2 ^ μ), ∏ b : Fin W_st,
              if actIn h d = false → rawRecv ℓ h d z b = false then (1 : K) else 0) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ d : Fin D_nbr,
              if ∀ (z : Fin (2 ^ μ)) (b : Fin W_st),
                  recv ℓ h d z b =
                    rawRecv ℓ h d ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                      Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩ b
              then (1 : K) else 0)) =
          if hTopo :
              (∀ h d, actOut h d = true →
                ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
              (∀ h' d', actIn h' d' = true →
                ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
            (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
            (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              let recv (d : Fin D_nbr) : Fin W_st → Bool :=
                if ha : actIn h d = true then
                  let hSrc := Classical.choose (hTopo.2 h d ha)
                  let zShift : Fin (2 ^ μ) :=
                    ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                      Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                  st ℓ.castSucc hSrc zShift
                else fun _ => false
              if checkStep ℓ (st ℓ.castSucc h z) (actIn h) recv (st ℓ.succ h z) = true
              then (1 : K) else 0) *
            (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)
          else 0 := fun ω st =>
        grid_route_collapse H μ L D_nbr W_st hL actOut eidOut actIn eidIn shiftIn hOutInj hInInj st _
      rw [Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun st _ => hCol ω st]
      by_cases hTopo :
          (∀ h d, actOut h d = true →
            ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
          (∀ h' d', actIn h' d' = true →
            ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d')
      · rw [dif_pos hTopo]
        exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun st _ => dif_pos hTopo
      · rw [dif_neg hTopo]
        trans ∑ _ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool,
            ∑ _st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool, (0 : K)
        · exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun st _ => dif_neg hTopo
        · simp only [Finset.sum_const_zero]
    · -- Size bound
      have hModSum : (∑ m : Mod, 3 * (net m).size) =
          3 * (N_init.size + (∑ ℓ : Fin L, (N_step ℓ).size) + N_out.size +
            L * N_rt.size + L * H * D_nbr * N_xor.size +
            L * H * D_nbr * 2 ^ μ * W_st * 3) := by
        rw [← Finset.mul_sum]; congr 1
        have hPin : ∀ ℓ h d z b, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, h, d, z, b))))))).size = 3 :=
          fun _ _ _ _ _ => by dsimp only [net, zeroPinGate]; rw [singleVertNet_size]; rfl
        have hRtSz : ∀ ℓ : Fin L, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl ℓ))))).size = N_rt.size := fun _ => rfl
        have hXorSz : ∀ ℓ h d, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, h, d))))))).size = N_xor.size :=
          fun _ _ _ => rfl
        simp only [Mod, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
        simp_rw [hPin, hRtSz, hXorSz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        dsimp only [net]
        ring
      have hCardInt : Fintype.card IntVar =
          H * 2 ^ μ * W_wit + (L + 1) * H * 2 ^ μ * W_st + 2 * L * H * D_nbr * 2 ^ μ * W_st := by
        simp only [IntVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
      have hStepSumR : ((∑ ℓ : Fin L, (N_step ℓ).size : ℕ) : ℝ) ≤
          (L : ℝ) * ((cBv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
            (cBv : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_sum]
        calc (∑ ℓ : Fin L, ((N_step ℓ).size : ℝ))
            ≤ ∑ _ℓ : Fin L, ((cBv : ℝ) * C_lk * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                (cBv : ℝ) * ((M_tot * u_step + 2 ^ u_step * u_step + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun ℓ _ => (Classical.choose_spec (hStepNet ℓ)).2.2
          _ = (L : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hModSum, hCardInt] at hNS
      rw [show cLgv = 60 * cBv + 60 from rfl]
      exact lgv_size_arith cBv C_lk C_rt ζ κ hClk hCrt
        H μ L D_nbr W_wit W_st w_chk B_e B_c totIn
        L_msg K_chk M_st h_st M_tot u_init u_step u_out
        N_init.size (∑ ℓ : Fin L, (N_step ℓ).size) N_out.size N_rt.size N_xor.size N.size
        (le_max_left _ _) rfl (by dsimp only [u_init]; omega) (by dsimp only [u_init]; omega)
        (by dsimp only [u_step]; omega) hInitS hStepSumR hOutS hRtS hXorS hNS
  · -- Case 2: At least one checker has empty support, and `1 ≤ H`, so RHS = 0 everywhere!
    refine ⟨constTrivNet totIn 0, constTrivNet_triv totIn 0, fun x => ?_, hConstSize 0⟩
    intro actOut eidOut actIn eidIn shiftIn inArr outArr _ _
    rw [constTrivNet_eval]
    by_cases hTopo :
        (∀ h d, actOut h d = true →
          ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
        (∀ h' d', actIn h' d' = true →
          ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d')
    · rw [dif_pos hTopo]; symm
      refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun st _ => ?_
      let h0 : Fin H := ⟨0, hHpos⟩
      let z0 : Fin (2 ^ μ) := ⟨0, h2μpos⟩
      by_cases h1 : ∃ a w s, checkInit a w s = true
      · by_cases h2 : ∀ ℓ : Fin L, ∃ s act r s', checkStep ℓ s act r s' = true
        · have h3 : ¬ ∃ s o, checkOut s o = true := fun h3 => hSat ⟨h1, h2, h3⟩
          have h0 : (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ h0) (Finset.prod_eq_zero (Finset.mem_univ z0)
              (if_neg (fun ht => h3 ⟨_, _, ht⟩)))
          rw [h0, mul_zero]
        · push Not at h2; obtain ⟨ℓ0, hℓ0⟩ := h2
          have h0 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
              let recv (d : Fin D_nbr) : Fin W_st → Bool :=
                if ha : actIn h d = true then
                  let hSrc := Classical.choose (hTopo.2 h d ha)
                  let zShift : Fin (2 ^ μ) :=
                    ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                      Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                  st ℓ.castSucc hSrc zShift
                else fun _ => false
              if checkStep ℓ (st ℓ.castSucc h z) (actIn h) recv (st ℓ.succ h z) = true
              then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ℓ0) (Finset.prod_eq_zero (Finset.mem_univ h0)
              (Finset.prod_eq_zero (Finset.mem_univ z0) (if_neg (fun ht => hℓ0 _ _ _ _ ht))))
          rw [h0, mul_zero, zero_mul]
      · have h0 : (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
            if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ h0) (Finset.prod_eq_zero (Finset.mem_univ z0)
            (if_neg (fun ht => h1 ⟨_, _, _, ht⟩)))
        rw [h0, zero_mul, zero_mul]
    · rw [dif_neg hTopo]

/-! ## Section 6: Part 2 — Deterministic-Propagation Specialization (`detGridVerify_exists`) -/

private lemma detGrid_collapse {K : Type} [Field K]
    (H μ L D_nbr W_in W_wit W_st W_out : ℕ)
    (initFn : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool))
    (stepFn : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
      (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool))
    (validFn : (Fin W_st → Bool) → Bool)
    (outFn : (Fin W_st → Bool) → (Fin W_out → Bool))
    (actIn : Fin H → Fin D_nbr → Bool)
    (srcOf : ∀ h d, actIn h d = true → Fin H)
    (shiftIn : Fin H → Fin D_nbr → Fin μ → Bool)
    (inArr : Fin H → Fin (2 ^ μ) → Fin W_in → Bool)
    (outArr : Fin H → Fin (2 ^ μ) → Fin W_out → Bool)
    (ω : Fin H → Fin (2 ^ μ) → Fin W_wit → Bool) :
    let runGrid : ℕ → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool) :=
      Nat.rec
        (fun h z => initFn (inArr h z) (ω h z))
        (fun t prev h z =>
          if ht : t < L then
            stepFn ⟨t, ht⟩ (prev h z) (actIn h)
              (fun d =>
                if ha : actIn h d = true then
                  let hSrc := srcOf h d ha
                  let zShift : Fin (2 ^ μ) :=
                    ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                      Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                  prev hSrc zShift
                else fun _ => false)
          else prev h z)
    (∑ st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool),
      (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if decide (st 0 h z = initFn (inArr h z) (ω h z)) = true then (1 : K) else 0) *
      (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        let recv (d : Fin D_nbr) : Fin W_st → Bool :=
          if ha : actIn h d = true then
            let hSrc := srcOf h d ha
            let zShift : Fin (2 ^ μ) :=
              ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
            st ℓ.castSucc hSrc zShift
          else fun _ => false
        if decide (st ℓ.succ h z = stepFn ℓ (st ℓ.castSucc h z) (actIn h) recv) = true
        then (1 : K) else 0) *
      (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if (validFn (st (Fin.last L) h z) && decide (outArr h z = outFn (st (Fin.last L) h z))) = true
        then (1 : K) else 0)) =
    if ∀ (h : Fin H) (z : Fin (2 ^ μ)),
        validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
    then (1 : K) else 0 := by
  intro runGrid
  let stStar : Fin (L + 1) → Fin H → Fin (2 ^ μ) → Fin W_st → Bool := fun t => runGrid t.1
  have hTerm : ∀ st,
      (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if decide (st 0 h z = initFn (inArr h z) (ω h z)) = true then (1 : K) else 0) *
      (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        let recv (d : Fin D_nbr) : Fin W_st → Bool :=
          if ha : actIn h d = true then
            let hSrc := srcOf h d ha
            let zShift : Fin (2 ^ μ) :=
              ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
            st ℓ.castSucc hSrc zShift
          else fun _ => false
        if decide (st ℓ.succ h z = stepFn ℓ (st ℓ.castSucc h z) (actIn h) recv) = true
        then (1 : K) else 0) *
      (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
        if (validFn (st (Fin.last L) h z) && decide (outArr h z = outFn (st (Fin.last L) h z))) = true
        then (1 : K) else 0) =
      if st = stStar ∧ ∀ (h : Fin H) (z : Fin (2 ^ μ)),
          validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
      then (1 : K) else 0 := by
    intro st
    by_cases hAll : st = stStar ∧ ∀ (h : Fin H) (z : Fin (2 ^ μ)),
        validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
    · rw [if_pos hAll]; rcases hAll with ⟨rfl, hVal⟩
      have hP1 : (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
          if decide (stStar 0 h z = initFn (inArr h z) (ω h z)) = true then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => if_pos (decide_eq_true rfl)
      have hP2 : (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
          let recv (d : Fin D_nbr) : Fin W_st → Bool :=
            if ha : actIn h d = true then
              let hSrc := srcOf h d ha
              let zShift : Fin (2 ^ μ) :=
                ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                  Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
              stStar ℓ.castSucc hSrc zShift
            else fun _ => false
          if decide (stStar ℓ.succ h z = stepFn ℓ (stStar ℓ.castSucc h z) (actIn h) recv) = true
          then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun ℓ _ => Finset.prod_eq_one fun h _ => Finset.prod_eq_one fun z _ =>
          if_pos (decide_eq_true (by dsimp only [stStar, runGrid, Fin.val_succ, Fin.val_castSucc]; rw [dif_pos ℓ.2]))
      have hP3 : (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
          if (validFn (stStar (Fin.last L) h z) && decide (outArr h z = outFn (stStar (Fin.last L) h z))) = true
          then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun h _ => Finset.prod_eq_one fun z _ =>
          if_pos (by dsimp only [stStar, Fin.val_last]; simp [(hVal h z).1, (hVal h z).2])
      rw [hP1, hP2, hP3, mul_one, mul_one]
    · rw [if_neg hAll]; by_contra hne
      have h1 : ∀ h z, st 0 h z = initFn (inArr h z) (ω h z) := fun h z => by
        by_contra hc
        have h0 : (∏ h' : Fin H, ∏ z' : Fin (2 ^ μ),
            if decide (st 0 h' z' = initFn (inArr h' z') (ω h' z')) = true then (1 : K) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ h) (Finset.prod_eq_zero (Finset.mem_univ z)
            (if_neg (by simp [hc])))
        rw [h0, zero_mul, zero_mul] at hne; exact hne rfl
      have h2 : ∀ (ℓ : Fin L) (h : Fin H) (z : Fin (2 ^ μ)),
          st ℓ.succ h z = stepFn ℓ (st ℓ.castSucc h z) (actIn h)
            (fun d =>
              if ha : actIn h d = true then
                let hSrc := srcOf h d ha
                let zShift : Fin (2 ^ μ) :=
                  ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                    Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                st ℓ.castSucc hSrc zShift
              else fun _ => false) := fun ℓ h z => by
        by_contra hc
        have h0 : (∏ ℓ' : Fin L, ∏ h' : Fin H, ∏ z' : Fin (2 ^ μ),
            let recv (d : Fin D_nbr) : Fin W_st → Bool :=
              if ha : actIn h' d = true then
                let hSrc := srcOf h' d ha
                let zShift : Fin (2 ^ μ) :=
                  ⟨z'.1 ^^^ (bitsToNat (shiftIn h' d) % 2 ^ μ),
                    Nat.xor_lt_two_pow z'.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                st ℓ'.castSucc hSrc zShift
              else fun _ => false
            if decide (st ℓ'.succ h' z' = stepFn ℓ' (st ℓ'.castSucc h' z') (actIn h') recv) = true
            then (1 : K) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ℓ) (Finset.prod_eq_zero (Finset.mem_univ h)
            (Finset.prod_eq_zero (Finset.mem_univ z) (if_neg (by simp [hc]))))
        rw [h0, mul_zero, zero_mul] at hne; exact hne rfl
      have h3 : ∀ h z, validFn (st (Fin.last L) h z) = true ∧ outArr h z = outFn (st (Fin.last L) h z) := fun h z => by
        by_contra hc
        have h0 : (∏ h' : Fin H, ∏ z' : Fin (2 ^ μ),
            if (validFn (st (Fin.last L) h' z') && decide (outArr h' z' = outFn (st (Fin.last L) h' z'))) = true
            then (1 : K) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ h) (Finset.prod_eq_zero (Finset.mem_univ z)
            (if_neg (by simp [hc])))
        rw [h0, mul_zero] at hne; exact hne rfl
      have hInd : ∀ (t : ℕ) (ht : t ≤ L), st ⟨t, Nat.lt_succ_of_le ht⟩ = runGrid t := by
        intro t; induction t with
        | zero => intro _; funext h z; exact h1 h z
        | succ t ih =>
          intro ht; funext h z
          let ℓ : Fin L := ⟨t, by omega⟩
          have hsc : ℓ.succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := Fin.ext rfl
          have hcs : ℓ.castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt ℓ.2)⟩ := Fin.ext rfl
          rw [← hsc, h2 ℓ h z, hcs, ih (Nat.le_of_lt ℓ.2)]
          dsimp only [runGrid]; rw [dif_pos ℓ.2]
      have hStEq : st = stStar := funext fun ⟨t, ht⟩ => hInd t (Nat.le_of_lt_succ ht)
      exact hAll ⟨hStEq, fun h z => by simpa [hStEq, stStar] using h3 h z⟩
  simp_rw [hTerm]
  by_cases hV : ∀ (h : Fin H) (z : Fin (2 ^ μ)),
      validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
  · simp [hV]
  · simp [hV]

end SimpleOmega94.LocalGridVerify

open SimpleOmega94

theorem solution :
    ∃ C_lgv : ℕ, 1 ≤ C_lgv ∧
      -- =======================================================================
      -- PART 1: General `L`-layer local witness-grid verifier (`witnessGridVerifyNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
              (∀ (N_src N_dst w : ℕ),
                let M : ℕ := max 1 (max N_src N_dst)
                let h_c : ℕ := max 1 (Nat.clog 2 M)
                h_c ^ a ≤ w + 1 →
                let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
                  let act_out (i : Fin N_src) : Bool :=
                    input ⟨i.1 * (w + 1), by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
                    input ⟨i.1 * (w + 1) + 1 + b.1, by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let act_in (j : Fin N_dst) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1), by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                      ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
                (netVol K activeBijFun : ℝ) ≤
                  C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
              ∀ (H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c : ℕ),
                1 ≤ L → 1 ≤ w_chk →
                let L_msg : ℕ := 2 ^ μ * W_st
                let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
                K_chk ≤ 2 ^ B_c →
                let N_chk : ℕ := H * D_nbr * K_chk
                let M_st : ℕ := max 1 N_chk
                let h_st : ℕ := max 1 (Nat.clog 2 M_st)
                h_st ^ a ≤ B_e + B_c + w_chk + 1 →
                ∀ (checkInit : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool) → Bool)
                  (checkStep : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
                    (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool) → Bool)
                  (checkOut : (Fin W_st → Bool) → (Fin W_out → Bool) → Bool),
                  let outSlotW : ℕ := 1 + B_e
                  let inSlotW : ℕ := 1 + B_e + μ
                  let topoOutW : ℕ := H * D_nbr * outSlotW
                  let topoInW : ℕ := H * D_nbr * inSlotW
                  let inArrW : ℕ := H * 2 ^ μ * W_in
                  let outArrW : ℕ := H * 2 ^ μ * W_out
                  let totIn : ℕ := topoOutW + topoInW + inArrW + outArrW
                  let M_tot : ℕ := H * 2 ^ μ
                  let u_init : ℕ := W_in + W_wit + W_st
                  let u_step : ℕ := W_st + D_nbr + D_nbr * W_st + W_st
                  let u_out : ℕ := W_st + W_out
                  ∃ N : TensorNet K totIn,
                    (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                    (∀ x : Fin totIn → Bool,
                      let actOut (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨(h.1 * D_nbr + d.1) * outSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                            Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let eidOut (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨(h.1 * D_nbr + d.1) * outSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                              Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let actIn (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let eidIn (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                              Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let shiftIn (h : Fin H) (d : Fin D_nbr) : Fin μ → Bool := fun j =>
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + B_e + j.1, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let inArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_in) : Bool :=
                        x ⟨topoOutW + topoInW + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_in ≤ H * 2 ^ μ * W_in :=
                            Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inArrW] at h1 ⊢; omega⟩
                      let outArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_out) : Bool :=
                        x ⟨topoOutW + topoInW + inArrW + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_out ≤ H * 2 ^ μ * W_out :=
                            Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, outArrW] at h1 ⊢; omega⟩
                      (∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
                        eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      (∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
                        eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      N.eval x =
                        if hTopo :
                            (∀ h d, actOut h d = true →
                              ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
                            (∀ h' d', actIn h' d' = true →
                              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
                          ∑ ω : Fin H → Fin (2 ^ μ) → (Fin W_wit → Bool),
                            ∑ st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool),
                              (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
                              (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                let recv (d : Fin D_nbr) : Fin W_st → Bool :=
                                  if ha : actIn h d = true then
                                    let hSrc := Classical.choose (hTopo.2 h d ha)
                                    let zShift : Fin (2 ^ μ) :=
                                      ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                                        Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                                    st ℓ.castSucc hSrc zShift
                                  else fun _ => false
                                if checkStep ℓ (st ℓ.castSucc h z) (actIn h) recv (st ℓ.succ h z) = true
                                then (1 : K) else 0) *
                              (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)
                        else 0) ∧
                    (N.size : ℝ) ≤
                      (C_lgv : ℝ) * (
                        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
                        ((M_tot * (u_init + L * u_step + u_out) +
                          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
                          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
                          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
                          totIn + L + 1 : ℕ) : ℝ) +
                        (L : ℝ) * C_rt * (M_st : ℝ) *
                          ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) ∧
      -- =======================================================================
      -- PART 2: Deterministic-propagation specialization (`detGridVerifyNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
              (∀ (N_src N_dst w : ℕ),
                let M : ℕ := max 1 (max N_src N_dst)
                let h_c : ℕ := max 1 (Nat.clog 2 M)
                h_c ^ a ≤ w + 1 →
                let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
                  let act_out (i : Fin N_src) : Bool :=
                    input ⟨i.1 * (w + 1), by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
                    input ⟨i.1 * (w + 1) + 1 + b.1, by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let act_in (j : Fin N_dst) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1), by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                      ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
                (netVol K activeBijFun : ℝ) ≤
                  C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
              ∀ (H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c : ℕ),
                1 ≤ L → 1 ≤ w_chk →
                let L_msg : ℕ := 2 ^ μ * W_st
                let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
                K_chk ≤ 2 ^ B_c →
                let N_chk : ℕ := H * D_nbr * K_chk
                let M_st : ℕ := max 1 N_chk
                let h_st : ℕ := max 1 (Nat.clog 2 M_st)
                h_st ^ a ≤ B_e + B_c + w_chk + 1 →
                ∀ (initFn : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool))
                  (stepFn : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
                    (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool))
                  (validFn : (Fin W_st → Bool) → Bool)
                  (outFn : (Fin W_st → Bool) → (Fin W_out → Bool)),
                  let outSlotW : ℕ := 1 + B_e
                  let inSlotW : ℕ := 1 + B_e + μ
                  let topoOutW : ℕ := H * D_nbr * outSlotW
                  let topoInW : ℕ := H * D_nbr * inSlotW
                  let inArrW : ℕ := H * 2 ^ μ * W_in
                  let outArrW : ℕ := H * 2 ^ μ * W_out
                  let totIn : ℕ := topoOutW + topoInW + inArrW + outArrW
                  let M_tot : ℕ := H * 2 ^ μ
                  let u_init : ℕ := W_in + W_wit + W_st
                  let u_step : ℕ := W_st + D_nbr + D_nbr * W_st + W_st
                  let u_out : ℕ := W_st + W_out
                  ∃ N : TensorNet K totIn,
                    (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                    (∀ x : Fin totIn → Bool,
                      let actOut (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨(h.1 * D_nbr + d.1) * outSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                            Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let eidOut (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨(h.1 * D_nbr + d.1) * outSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                              Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let actIn (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let eidIn (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                              Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let shiftIn (h : Fin H) (d : Fin D_nbr) : Fin μ → Bool := fun j =>
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + B_e + j.1, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let inArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_in) : Bool :=
                        x ⟨topoOutW + topoInW + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_in ≤ H * 2 ^ μ * W_in :=
                            Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inArrW] at h1 ⊢; omega⟩
                      let outArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_out) : Bool :=
                        x ⟨topoOutW + topoInW + inArrW + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_out ≤ H * 2 ^ μ * W_out :=
                            Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, outArrW] at h1 ⊢; omega⟩
                      (∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
                        eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      (∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
                        eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      N.eval x =
                        if hTopo :
                            (∀ h d, actOut h d = true →
                              ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
                            (∀ h' d', actIn h' d' = true →
                              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
                          ∑ ω : Fin H → Fin (2 ^ μ) → (Fin W_wit → Bool),
                            let runGrid : ℕ → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool) :=
                              Nat.rec
                                (fun h z => initFn (inArr h z) (ω h z))
                                (fun t prev h z =>
                                  if ht : t < L then
                                    stepFn ⟨t, ht⟩ (prev h z) (actIn h)
                                      (fun d =>
                                        if ha : actIn h d = true then
                                          let hSrc := Classical.choose (hTopo.2 h d ha)
                                          let zShift : Fin (2 ^ μ) :=
                                            ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                                              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                                          prev hSrc zShift
                                        else fun _ => false)
                                  else prev h z)
                            if ∀ (h : Fin H) (z : Fin (2 ^ μ)),
                                validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
                            then (1 : K) else 0
                        else 0) ∧
                    (N.size : ℝ) ≤
                      (C_lgv : ℝ) * (
                        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
                        ((M_tot * (u_init + L * u_step + u_out) +
                          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
                          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
                          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
                          totIn + L + 1 : ℕ) : ℝ) +
                        (L : ℝ) * C_rt * (M_st : ℝ) *
                          ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) := by
  refine ⟨LocalGridVerify.cLgv,
    by rw [show LocalGridVerify.cLgv = 60 * LocalGridVerify.cBv + 60 from rfl]; omega, ?_, ?_⟩
  · intro k _ hWide
    exact LocalGridVerify.witnessGridVerify_exists k hWide
  · intro k _ hWide
    obtain ⟨κ, C_lk, hκ0, hκ1, hClk, hMain⟩ := LocalGridVerify.witnessGridVerify_exists k hWide
    refine ⟨κ, C_lk, hκ0, hκ1, hClk, ?_⟩
    intro K _ ι a C_rt ζ ha hCrt hζ hBij H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c
      hL hw L_msg K_chk hBc N_chk M_st h_st hWideRt initFn stepFn validFn outFn
    obtain ⟨N, hNT, hNE, hNS⟩ := hMain K ι a C_rt ζ ha hCrt hζ hBij
      H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c hL hw hBc hWideRt
      (fun a w s => decide (s = initFn a w))
      (fun ℓ s act r s' => decide (s' = stepFn ℓ s act r))
      (fun s o => validFn s && decide (o = outFn s))
    refine ⟨N, hNT, fun x => ?_, hNS⟩
    intro actOut eidOut actIn eidIn shiftIn inArr outArr hOutInj hInInj
    rw [hNE x hOutInj hInInj]
    split_ifs with hTopo
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simpa using LocalGridVerify.detGrid_collapse (K := K) H μ L D_nbr W_in W_wit W_st W_out
        initFn stepFn validFn outFn actIn (fun h d ha => Classical.choose (hTopo.2 h d ha))
        shiftIn inArr outArr ω
    · rfl
