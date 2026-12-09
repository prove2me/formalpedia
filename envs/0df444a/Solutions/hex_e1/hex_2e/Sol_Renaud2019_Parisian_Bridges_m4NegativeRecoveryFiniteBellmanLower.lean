-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4NegativeRecoveryFiniteBellmanLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:03:41.331909+00:00
-- url     : https://prove2.me/submissions/f0225006-c416-401a-8051-1877bf4a2843

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_27.hex_e5.Thm_Renaud2019_Parisian_Bridges_m4ZeroGridOptimalFeedback
import Theorems.hex_ca.hex_36.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridCash
import Theorems.hex_18.hex_ff.Thm_Renaud2019_Parisian_Bridges_m4FiniteErrorRemoval
import Theorems.hex_de.hex_a4.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryStopping
import Theorems.hex_8a.hex_f8.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridStopping
import Theorems.hex_69.hex_51.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryWeightLimit
import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Each finite-grid zero-start Bellman value may be attained in the
negative-start model after recovery, up to arbitrary ε. Exhausting the
recoveries gives the full exact stopped-clock multiplier. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hx : x ≤ 0) (hp : 0 < p) (hq : 0 ≤ q)
    (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤)
    (hTerm : ∀ z, V n z = 0) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ z, V i z = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 z), ENNReal.ofReal d+C i (z-d)) →
    killedUpValue L p q x 0 * V 0 0 ≤ optimalValue L p q x := by
  letI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  intro hRec
  let T := firstUp L x 0
  let U (t : ℝ≥0) (ω : Ω) := x+L.X t ω
  let w (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal (Real.exp
    (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  let J (ω : Ω) := w (T ω).toNNReal ω
  let c (m : ℕ) := ∫⁻ ω, if T ω ≤ (m:ℝ≥0∞) then J ω else 0 ∂P
  obtain ⟨hT,hContact⟩ := Bridges.m4NegativeRecoveryStopping L hL x hx
  have hTm : Measurable T := hT.measurable.mono hT.measurableSpace_le le_rfl
  have hJ : Measurable J :=
    (Bridges.m4JointPolicyOccupationWeight U
      (measurable_const.add (chat04_levy_joint_time_state_measurable L)) p q).comp
      (hTm.ennreal_toNNReal.prodMk measurable_id)
  have hc : (⨆ m, c m) = killedUpValue L p q x 0 := by
    refine (Bridges.m4CappedRecoveryWeightLimit P T hTm J hJ).trans ?_
    unfold killedUpValue
    apply lintegral_congr
    intro ω
    by_cases h : T ω = ⊤
    · simp [T,h]
    · have h' : T ω < ⊤ := lt_top_iff_ne_top.mpr h
      simpa only [T,J,w,U,if_pos h',if_neg h,ENNReal.coe_toNNReal_eq_toReal]
  have hw (t : ℝ≥0) (ω : Ω) : w t ω ≤ 1 := by
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr _)
    change -q*(t:ℝ)-p*(negativeOccupation U t ω).toReal ≤ 0
    exact sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2).trans
      (mul_nonneg hp.le ENNReal.toReal_nonneg))
  have hc1 (m : ℕ) : c m ≤ 1 := by
    refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans_eq (by simp)
    by_cases h : T ω ≤ (m:ℝ≥0∞) <;> simp [h,J,hw]
  rw [←hc,ENNReal.iSup_mul]
  refine iSup_le fun m => Bridges.m4FiniteErrorRemoval n _ _ ?_
  intro ε hε hεtop
  obtain ⟨a,ha,hA,hPay⟩ := Bridges.m4ZeroGridOptimalFeedback L hL h hh p q hp.le hq n ε hε hεtop
    V hV hTerm hRec
  let s (ω : Ω) := (min (T ω) (m:ℝ≥0∞)).toNNReal
  let E : Set Ω := {ω | T ω ≤ (m:ℝ≥0∞)}
  have H (i : ℕ) := Bridges.m4CappedRecoveryGridStopping T hT (m:ℝ≥0) ((i:ℝ≥0)*h)
  have hS (i : ℕ) : IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)) :=
    (H i).choose
  have hE (i : ℕ) : MeasurableSet[(hS i).measurableSpace] E := (H i).choose_spec
  have hs (ω : Ω) (he : ω ∈ E) : s ω = (T ω).toNNReal := by
    change T ω ≤ (m:ℝ≥0∞) at he
    simp [s,min_eq_left he]
  have hX (ω : Ω) (he : ω ∈ E) : x+L.X (s ω) ω = 0 := by
    rw [hs ω he]
    exact hContact ω ((show T ω ≤ (m:ℝ≥0∞) from he).trans_lt (ENNReal.natCast_lt_top m))
  obtain ⟨D,hD,hReward⟩ := Bridges.m4TransportFeedbackGridCash L x p q s h hh n E hS hE hX a ha hA
  have hc' : (∫⁻ ω, if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
        -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0 ∂P) = c m := by
    apply lintegral_congr
    intro ω
    by_cases he : ω ∈ E
    · have ht : T ω ≤ (m:ℝ≥0∞) := he
      simp only [c,if_pos he,if_pos ht,hs ω he,J,w,U]
    · have ht : ¬T ω ≤ (m:ℝ≥0∞) := he
      simp only [c,if_neg he,if_neg ht]
  have hSup : occupationPolicyValue L p q x D ≤ optimalValue L p q x := by
    rw [←(occupation_discount L hL p q hp hq).2 x D hD]
    exact le_iSup_of_le D (le_iSup_of_le hD le_rfl)
  have hLow := mul_le_mul_right hPay (c m)
  rw [mul_add] at hLow
  refine hLow.trans (add_le_add ?_ ((mul_le_mul_left (hc1 m) _).trans_eq (one_mul _)))
  refine le_trans (le_of_eq ?_) hSup
  rw [hReward]
  congr 1
  apply lintegral_congr
  intro ω
  by_cases he : ω ∈ E
  · have ht : T ω ≤ (m:ℝ≥0∞) := he
    simp only [if_pos he,if_pos ht,hs ω he,J,w,U]
  · have ht : ¬T ω ≤ (m:ℝ≥0∞) := he
    simp only [if_neg he,if_neg ht]
