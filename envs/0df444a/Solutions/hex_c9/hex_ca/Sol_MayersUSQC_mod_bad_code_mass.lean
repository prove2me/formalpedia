-- Prove2me | solution 1 for MayersUSQC.mod_bad_code_mass
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:10:20.862161+00:00
-- url     : https://prove2.me/submissions/0460cec1-88ea-4185-a1b6-ce85c99cba53

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Theorems.hex_38.hex_58.Thm_MayersUSQC_lemma_4
import Theorems.hex_1f.hex_b5.Thm_MayersUSQC_pf_view_sum_le_one

open MayersUSQC Classical Matrix
open scoped ComplexOrder
set_option maxHeartbeats 400000

private abbrev Mat (m : ℕ) (I : Type) := Matrix (Fin m) I (ZMod 2)

private lemma countBad {I : Type} [Fintype I] [DecidableEq I] {m r n : ℕ} (e : Fin n ≃ I)
    (F : Mat r I) (τ t L : ℝ) (ht : 0 < τ)
    (hm : (m:ℝ) + r ≤ (1-τ)*n)
    (hd : t ≤ H2inv (1-((m:ℝ)+r)/n-τ)*n)
    (hl : (2:ℝ)^(-(τ*n)) ≤ L) :
    (∑ K : Mat m I, if ¬ dWGe F K t then (1:ℝ) else 0) ≤ ∑ _ : Mat m I, L := by
  let E : Mat m (Fin n) ≃ Mat m I := Matrix.reindex (Equiv.refl _) e
  let G : Mat r (Fin n) := F.submatrix id e
  let T := H2inv (1-((m:ℝ)+r)/n-τ)*n
  have transfer (K : Mat m (Fin n)) (h : dWGt G K T) : dWGe F (E K) t := by
    rintro x ⟨u,w,hw,rfl⟩
    have hwt (z : I → ZMod 2) : hammingWt (z ∘ e) = hammingWt z := by
      unfold hammingWt
      apply Finset.card_bij' (fun i _ => e i) (fun i _ => e.symm i) <;> simp
    rw [← hwt]
    apply hd.trans
    apply le_of_lt
    apply h
    refine ⟨u,w,hw,?_⟩
    ext i
    simp [E, G, Matrix.vecMul, dotProduct]
  have h := lemma_4 τ ht G hm
  have hc : (Fintype.card (Mat m (Fin n)) : ℝ) = 2^(m*n) := by
    change (Fintype.card (Fin m → Fin n → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E (fun _ => L)]
  have aux : (∑ K : Mat m (Fin n), if ¬ dWGe F (E K) t then (1:ℝ) else 0) +
      (∑ K : Mat m (Fin n), if dWGt G K T then (1:ℝ) else 0) ≤
      ∑ _ : Mat m (Fin n), (1:ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro K _
    by_cases hk : dWGt G K T
    · simp [hk, transfer K hk]
    · simp only [hk, if_false, add_zero]; split <;> norm_num
  conv at aux => lhs; rhs; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hc] at aux
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
  have pos : (0:ℝ) < 2^(m*n) := by positivity
  have h' := (lt_div_iff₀ pos).mp h
  unfold T at aux
  linarith [mul_le_mul_of_nonneg_left hl pos.le]

private def bad {N : ℕ} (P : Params) (rule : CodeRule N) (p : PubPre N)
    (K : Mat (rule.m0 p) p.keySet) : Prop :=
  X2' P rule p ∧ X3 P rule p ∧ ¬ dWGe (rule.F p) K (2 * (dPlus P P.ε p : ℝ))

private lemma centered {N : ℕ} (P : Params) (ht : 0 < P.τ) (rule : CodeRule N) (p : PubPre N) :
    (∑ K : Mat (rule.m0 p) p.keySet, ((if bad P rule p K then (1:ℝ) else 0) -
      (2:ℝ)^(-(P.τ * P.nEmin)))) ≤ 0 := by
  rw [Finset.sum_sub_distrib, sub_nonpos]
  by_cases hv : X2' P rule p ∧ X3 P rule p
  · have hn : (0:ℝ) < p.nE := by exact_mod_cast hv.1.1
    have h0 := hv.1.2.1
    have hd := hv.1.2.2
    unfold x2Arg at h0 hd
    rw [add_comm (rule.r p : ℝ)] at h0 hd
    have hm : (rule.m0 p:ℝ) + rule.r p ≤ (1-P.τ)*p.nE :=
      (div_le_iff₀ hn).mp (by linarith)
    have hl : (2:ℝ)^(-(P.τ * p.nE)) ≤ (2:ℝ)^(-(P.τ * P.nEmin)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hv.2.1) ht.le)
    let e := (Fintype.equivFinOfCardEq (show Fintype.card p.keySet = p.nE by
      simp [PubPre.nE])).symm
    have hc := countBad (m := rule.m0 p) e (rule.F p) P.τ (2 * (dPlus P P.ε p : ℝ)) ((2:ℝ)^(-(P.τ * P.nEmin))) ht hm hd hl
    refine le_trans ?_ hc
    apply Finset.sum_le_sum
    intro K _
    by_cases hh : dWGe (rule.F p) K (2 * (dPlus P P.ε p : ℝ)) <;> simp [bad, hh, hv.1, hv.2]
  apply Finset.sum_le_sum
  intro K _
  rw [if_neg (show ¬ bad P rule p K from fun h => hv ⟨h.1,h.2.1⟩)]
  positivity

private lemma marginalSum {N : ℕ} {rule : CodeRule N} {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (c : ModInput N rule) (ψ : (Fin N → ZMod 2) → ℂ) :
    ∑ j, (star ψ ⬝ᵥ (A.M c j *ᵥ ψ)).re = (star ψ ⬝ᵥ (A.Mh c.1.bt c.1.h *ᵥ ψ)).re := by
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, A.marginal]
private lemma finitePre (N : ℕ) : Finite (ModPre N) := by
  apply Finite.of_injective (fun q : ModPre N => (q.bt, q.a, q.R, q.h, q.gEbar))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp


private lemma collapse {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ) (a : X) (b : ℝ) :
    (∑ x, f x * (if a = x then b else 0)) = f a * b := by
  simp [mul_ite]

private lemma shift {X : Type} [Fintype X] (p : X → ℝ) (E : X → Prop)
    (L : ℝ) (hl : 0 ≤ L) (hm : ∑ x, p x ≤ 1)
    (h : ∑ x, ((if E x then (1:ℝ) else 0) - L)*p x ≤ 0) :
    (∑ x, if E x then p x else 0) ≤ L := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sub_nonpos] at h
  exact h.trans (mul_le_of_le_one_right hl hm)

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N)
    {J : Type} [Fintype J] (A : EveBobAttack N rule J) :
    probEvent (modLaw P rule A) (fun x =>
      X2' P rule x.1.1.1.toPub ∧ X3 P rule x.1.1.1.toPub ∧
      ¬ dWGe (rule.F x.1.1.1.toPub) x.1.1.2.2 (2 * (dPlus P P.ε x.1.1.1.toPub : ℝ))) ≤
    (2 : ℝ) ^ (-(P.τ * P.nEmin)) := by
  let : Fintype (ModPre N) := @Fintype.ofFinite _ (finitePre N)
  let X := KeyView (ModView N rule J) (modLen rule)
  let E := fun x : X => bad P rule x.1.1.1.toPub x.1.1.2.2
  let L := (2:ℝ)^(-(P.τ * P.nEmin))
  change probEvent (modLaw P rule A) E ≤ L
  unfold probEvent
  rw [tsum_fintype]
  apply shift _ E L (by unfold L; positivity)
  · rw [Fintype.sum_sigma]
    exact pf_view_sum_le_one N P hδ hpT hpT1 hε rule A Finset.univ
  let f := fun x : X => (if E x then (1:ℝ) else 0) - L
  change ∑ x, f x * modLaw P rule A x ≤ 0
  simp only [modLaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro bt _
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro R _
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro h _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset J))]
  conv =>
    lhs; arg 2; ext K; arg 2; ext j
    rw [collapse]
  let q := modPre bt a R g h
  let s := rule.F q.toPub *ᵥ (fun i => g i.1)
  change (∑ K : Mat (rule.m0 q.toPub) q.toPub.keySet, ∑ j : J,
    ((if bad P rule q.toPub K then (1:ℝ) else 0) - L) *
    (tapePrior P.pT R * ((2:ℝ)^(rule.m0 q.toPub * q.toPub.nE))⁻¹ *
    (star (bb84 g a) ⬝ᵥ (A.M ⟨q,s,K⟩ j *ᵥ bb84 g a)).re)) ≤ 0
  simp only [← Finset.mul_sum, marginalSum]
  let w := tapePrior P.pT R * ((2:ℝ)^(rule.m0 q.toPub * q.toPub.nE))⁻¹ *
    (star (bb84 g a) ⬝ᵥ (A.Mh bt h *ᵥ bb84 g a)).re
  have hw : 0 ≤ w := by
    apply mul_nonneg
    · unfold tapePrior
      have : 0 ≤ 1-P.pT := sub_nonneg.mpr hpT1
      positivity
    exact (((A.Mh_povm bt).1 h).dotProduct_mulVec_nonneg _).1
  change (∑ K : Mat (rule.m0 q.toPub) q.toPub.keySet,
    ((if bad P rule q.toPub K then (1:ℝ) else 0) - L) * w) ≤ 0
  rw [← Finset.sum_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (centered P hτ rule q.toPub) hw
