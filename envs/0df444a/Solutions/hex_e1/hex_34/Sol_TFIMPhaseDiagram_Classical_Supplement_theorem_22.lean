-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.Supplement.theorem_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:01:18.415464+00:00
-- url     : https://prove2.me/submissions/c19b36d1-12ab-41e5-8208-a9d92b500592

import Theorems.hex_d1.hex_41.Thm_TFIMPhaseDiagram_Classical_Supplement_prop_28
import Theorems.hex_e3.hex_6e.Thm_TFIMPhaseDiagram_Classical_Supplement_prop_25
import Theorems.hex_2c.hex_94.Thm_TFIMPhaseDiagram_Classical_Supplement_lemma_27

set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.Supplement.T22

lemma isClosedD_of_isClosed (F : Set CircleL2) (hF : IsClosed F) :
    MFGLimit.LDP.IsClosedD (edist : CircleL2 → CircleL2 → ℝ≥0∞) F := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hx
  refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.2 hε, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_edist]
  rw [Set.mem_setOf_eq, edist_comm] at hy
  have hne : edist y x ≠ ⊤ := edist_ne_top y x
  have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hy
  rwa [ENNReal.toReal_ofReal hε.le] at this

/-- From `s⁻¹ log q < c` (real `c`, positive speed `s`) to `q.toReal ≤ exp (s c)`. -/
lemma speedLog_bound (s : ℝ) (hs : 0 < s) (q : ℝ≥0∞) (hq : q ≤ 1) (c : ℝ)
    (h : ReflectedRWLDP.SamplePath.speedLog s q < (c : EReal)) : q.toReal ≤ Real.exp (s * c) := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0]; simp [(Real.exp_pos _).le]
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 hqt
  unfold ReflectedRWLDP.SamplePath.speedLog at h
  rw [ENNReal.log_pos_real h0 hqt, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at h
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.2
  have := mul_lt_mul_of_pos_left h hs
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  exact this.le

end TFIMPhaseDiagram.Classical.Supplement.T22

open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement
  TFIMPhaseDiagram.Classical.Supplement.T22 in
theorem solution (b η : ℝ) (h : supercritical b η) :
    IsMagnetization b η (magnetization b η) ∧ 0 < functionalGap b η / 2 ∧
    ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (cwLaw b η n).real {σ | δ ≤ ‖averageL2 σ - constL2 (magnetization b η)‖ ∧
        δ ≤ ‖averageL2 σ - constL2 (-magnetization b η)‖} ≤
        Real.exp (-(n : ℝ) * (functionalGap b η / 2) * δ^2) := by
  obtain ⟨hM, hfg, -⟩ := lemma_27 b η h
  obtain ⟨-, -, hmap, -, -, -, -⟩ := prop_25 b η h
  obtain ⟨-, -, hLDP, hall⟩ := prop_28 b η h
  refine ⟨hM, by linarith, fun δ hδ => ?_⟩
  set m := magnetization b η
  set fg := functionalGap b η
  set F : Set CircleL2 := {x | δ ≤ ‖x - constL2 m‖ ∧ δ ≤ ‖x - constL2 (-m)‖} with hFdef
  have hFc : IsClosed F :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  -- the rate is at least fg δ² on F
  have hrate : ∀ x ∈ F, ((fg * δ ^ 2 : ℝ) : EReal) ≤ cwRate b η x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hall x
    have hpd : δ ^ 2 ≤ phaseDistanceSq m x := by
      unfold phaseDistanceSq
      exact le_min (pow_le_pow_left₀ hδ.le hx.1 2) (pow_le_pow_left₀ hδ.le hx.2 2)
    have : fg * δ ^ 2 ≤ phi b η (constL2 (b * m)) - phi b η (b • x) :=
      (mul_le_mul_of_nonneg_left hpd hfg.le).trans h2
    exact (EReal.coe_le_coe_iff.2 this).trans h1
  obtain ⟨-, -, hp, hL⟩ := hLDP
  have hup := hL.2 F (isClosedD_of_isClosed F hFc)
  have hinf : ENNReal.ofReal (fg * δ ^ 2) ≤ ⨅ x ∈ F, (cwRate b η x).toENNReal := by
    refine le_iInf₂ fun x hx => ?_
    have := EReal.toENNReal_le_toENNReal (hrate x hx)
    rwa [EReal.real_coe_toENNReal] at this
  have hlt : -(((⨅ x ∈ F, (cwRate b η x).toENNReal : ℝ≥0∞)) : EReal) < (((-(fg / 2 * δ ^ 2)) : ℝ) : EReal) := by
    have h1 : -(((⨅ x ∈ F, (cwRate b η x).toENNReal : ℝ≥0∞)) : EReal) ≤ -((ENNReal.ofReal (fg * δ ^ 2) : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf)
    refine lt_of_le_of_lt h1 ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    have : 0 < fg * δ ^ 2 := by positivity
    linarith
  have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hup hlt)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N + 1, Nat.succ_pos N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := hN k (by omega)
  have hmeas : MeasurableSet F := hFc.measurableSet
  let _ : ∀ k : ℕ, IsProbabilityMeasure (tiltedAverageLaw b η (k+1)) := hp
  have hPk : (Measure.infinitePi (fun k => tiltedAverageLaw b η (k+1))) {ω | ω k ∈ F} =
      tiltedAverageLaw b η (k+1) F := by
    rw [← Measure.infinitePi_map_eval (fun k => tiltedAverageLaw b η (k+1)) k,
      Measure.map_apply (measurable_pi_apply k) hmeas]
    rfl
  rw [hPk] at hk
  have hq1 : tiltedAverageLaw b η (k+1) F ≤ 1 := prob_le_one
  have hb := speedLog_bound ((k+1 : ℕ) : ℝ) (by positivity) _ hq1 _ hk
  have hae : AEMeasurable averageL2 (cwLaw b η (k+1)) := by
    by_contra hna
    have h0 := Measure.map_of_not_aemeasurable hna
    have h1 := hp k
    rw [hmap (k+1) (Nat.succ_pos k), h0] at h1
    exact (IsProbabilityMeasure.ne_zero (0 : Measure CircleL2)) rfl
  rw [hmap (k+1) (Nat.succ_pos k), Measure.map_apply_of_aemeasurable hae hmeas] at hb
  refine le_trans (le_of_eq rfl) (hb.trans (le_of_eq ?_))
  congr 1; push_cast; ring
