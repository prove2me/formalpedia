-- Prove2me | solution 1 for CryptoMiningMFG.eq_2_10_all_active
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:51:29.399985+00:00
-- url     : https://prove2.me/submissions/bfd78489-66fc-4c33-afcb-cf955cc6117f

import Mathlib
import Definitions.hex_16.hex_a1.Def_CryptoMiningMFG_IsEquilibrium
import Theorems.hex_5e.hex_4c.Thm_CryptoMiningMFG_value_product_form

open MeasureTheory CryptoMiningMFG

private noncomputable def response (P : Model) (b : ℝ) : ℝ :=
  if b < P.K * P.w / (P.M * P.c) then
    -P.M * b + Real.sqrt (P.K * P.M * b * P.w / P.c)
  else 0

private lemma feedback_eq (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t : ℝ) (ht : t ∈ Set.Icc P.t0 P.T) (x : ℝ) :
    optRate P abar t x = response P (abar t) := by
  obtain ⟨_, hp, _, hratio⟩ := (value_product_form P abar ha t ht).2 x
  have hdelta := (div_eq_iff hp.ne').mp hratio
  unfold optRate response
  rw [hdelta]
  have hc := P.c_pos.ne'
  have hM := P.M_pos.ne'
  congr 1 <;> congr 1 <;> field_simp [hc, hM, hp.ne']

private lemma fixed_point (P : Model) {b : ℝ} (hb : 0 < b)
    (heq : b = response P b) : b = P.aStar := by
  unfold response at heq
  split_ifs at heq with h
  · have hw : 0 < P.w := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.γ_pos) P.r_pos))) P.γ_pos
    have hsq := Real.sq_sqrt (div_pos (mul_pos (mul_pos (mul_pos P.K_pos P.M_pos) hb) hw) P.c_pos).le
    have hs : Real.sqrt (P.K * P.M * b * P.w / P.c) = (1 + P.M) * b := by linarith
    rw [hs] at hsq
    apply (eq_div_iff (mul_ne_zero P.c_pos.ne' (pow_ne_zero _ (by linarith [P.M_pos])))).mpr
    apply mul_right_cancel₀ hb.ne'
    have H := (eq_div_iff P.c_pos.ne').mp hsq
    linarith only [H]
  · exact (hb.ne' heq).elim

theorem solution (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0]
    (abar : ℝ → ℝ) (heq : IsEquilibrium P m0 abar) :
    ∀ t ∈ Set.Icc P.t0 P.T, (∀ x : ℝ, 0 < optRate P abar t x) ∧ abar t = P.aStar := by
  intro t ht
  obtain ⟨ha, _, ψ, _, hmean⟩ := heq
  have hb := ha.2 t ht
  have hm := hmean t ht
  simp_rw [feedback_eq P abar ha t ht] at hm
  let _ : IsProbabilityMeasure clockLaw := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure 1)))
  simp only [lintegral_const, measure_univ, mul_one] at hm
  have hpos : 0 < response P (abar t) :=
    ENNReal.ofReal_pos.mp (hm ▸ ENNReal.ofReal_pos.mpr hb)
  have hfix := (ENNReal.ofReal_eq_ofReal_iff hb.le hpos.le).mp hm
  exact ⟨fun x => (feedback_eq P abar ha t ht x).symm ▸ hpos, fixed_point P hb hfix⟩
