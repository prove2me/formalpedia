-- Prove2me | solution 1 for ShapleyFair.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:59:13.791311+00:00
-- url     : https://prove2.me/submissions/142ee60b-a2b9-4c5b-9e21-8f106d328f3a

import Theorems.hex_1c.hex_86.Thm_ShapleyFair_corollary_A_2
import Theorems.hex_ac.hex_b3.Thm_ShapleyFair_theorem_3_1

open ShapleyFair Finset

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (ε δ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hδ : 0 < δ ∧ δ < 1) :
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ x ell,
      IsCPOptimal I (sampleEstimate I ω) x ell →
      Feasible x ∧ IsSVF I ((1 + ε) * optimalRatio I) x} ≥
      1 - δ := by
  classical
  intro T
  let A := {α : ℝ | ∃ x : Allocation n m, Feasible x ∧ IsSVF I α x}
  have ne : A.Nonempty := ⟨_, theorem_3_1 hn I hI⟩
  have hopt : 1 ≤ optimalRatio I := le_csInf ne (by rintro a ⟨x,_,h⟩;exact h.1)
  have he := hε.1
  have h1 : 1 ≤ (1+ε)*optimalRatio I := by nlinarith
  refine le_trans (corollary_A_2.2 hn I hI ε δ he hδ) ?_
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hs
  simp only [mem_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hs ⊢
  refine fun x ell hcp => ⟨hcp.1.1,h1,fun i => ?_⟩
  have hv := hI.1.1 i _ (hcp.1.1.1 i)
  have estimate (α : ℝ) (ha : α ∈ A) :
      shapleyValue I i ≤ I.value i (x i) * ((1+ε)*α) := by
    obtain ⟨y,hy,hα⟩ := ha
    have hpos : 0 < α := lt_of_lt_of_le zero_lt_one hα.1
    have hr : 0 < (1+ε/3)*α := by positivity
    have lower : 1/((1+ε/3)*α) ≤ ell := by
      apply hcp.2 y
      refine ⟨hy,fun j => ?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (hs j).2 (one_div_pos.mpr hr).le) ?_
      exact le_trans (le_of_eq (by field_simp)) (hα.2 j)
    by_cases hp : 0 < shapleyValue I i
    case neg => exact (le_of_not_gt hp).trans (mul_nonneg hv (by positivity))
    have hlow : 0 ≤ (1-ε/3)*shapleyValue I i := mul_nonneg (by linarith [hε.2]) hp.le
    have bnd := (mul_le_mul lower (hs i).1 hlow ((one_div_pos.mpr hr).le.trans lower)).trans (hcp.1.2 i)
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hr] at bnd
    have hfac : 1+ε/3 ≤ (1-ε/3)*(1+ε) := by nlinarith [hε.2]
    apply le_of_mul_le_mul_left _ (by linarith [hε.2] : 0 < 1-ε/3)
    linarith only [bnd,mul_le_mul_of_nonneg_left hfac (mul_nonneg hv hpos.le)]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h1)).mpr
  rw [← mul_assoc]
  rcases hv.eq_or_lt with hz | hp
  · obtain ⟨α,hα⟩ := ne
    simpa [← hz] using estimate α hα
  rw [mul_comm _ (optimalRatio I)]
  apply (div_le_iff₀ (mul_pos hp (by positivity : 0 < 1+ε))).mp
  apply le_csInf ne
  intro α hα
  rw [div_le_iff₀ (by positivity)]
  linarith only [estimate α hα]
