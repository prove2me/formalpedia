-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_bergmanProj_hyp_abf77f60f567
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:40.03483+00:00
-- url     : https://prove2.me/submissions/58df0807-51a9-4d9b-9a60-525395361cd4

import Mathlib
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Definitions.hex_c1.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
import Definitions.hex_be.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
import Definitions.hex_45.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
import Definitions.hex_dc.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExtDelta
import Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
import Theorems.hex_22.hex_82.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
import Theorems.hex_c2.hex_50.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution :
    (∀ k, ContinuousOn (exEmb.wt 2 k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exEmb.wt 2 k x = exEmb.wt 2 l x + Real.log (‖exEmb.L₂.g k l x * exEmb.L.g k l x ^ 2‖ ^ 2)) ∧
    (∀ k, ContinuousOn (exOne k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exOne k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ 2 * exOne l x) ∧
    topNormSq exEmb.A (exEmb.wt 2) exOne < ⊤ ∧ exOne ≠ 0 := by
  refine ⟨fun k => ?_, fun k l x _ => ?_, fun k => continuousOn_const,
    fun k l x _ => by simp [exOne, jac_flat, trivLB], ?_, fun h => ?_⟩
  · apply Continuous.continuousOn
    have h1 : ∀ y, (∑ i : Fin 1, ‖exE₂ i k y‖ ^ 2) = 1 := fun y => by simp [exE₂]
    have h2 : ∀ y, (∑ i : Fin 2, ‖exE i k y‖ ^ 2) = 1 + ‖y 0‖ ^ 2 := fun y => by
      simp [exE, Fin.sum_univ_two]
    have e : exEmb.wt 2 k ∘ (exEmb.A.chart k).symm =
        fun y => Real.log 1 + ((2 : ℕ) : ℝ) * Real.log (1 + ‖y 0‖ ^ 2) := by
      funext y
      change Real.log (∑ i : Fin 1, ‖exE₂ i k y‖ ^ 2) +
        ((2 : ℕ) : ℝ) * Real.log (∑ i : Fin 2, ‖exE i k y‖ ^ 2) = _
      rw [h1, h2]
    rw [e]
    exact continuous_const.add (continuous_const.mul
      ((continuous_const.add ((continuous_apply 0).norm.pow 2)).log fun y =>
        (by positivity : (0 : ℝ) < 1 + ‖y 0‖ ^ 2).ne'))
  · have hkl : k = l := Subsingleton.elim k l
    subst hkl
    simp [trivLB]
  · change chartIntegral (flatAtlas 1) _ < ⊤
    rw [chartIntegral_flat]
    simp only [exOne, norm_one, one_pow, mul_one]
    simp only [exp_neg_wt]
    simpa using lintegral_inv_one_add_sq_sq_lt_top 2
  · have := congr_fun (congr_fun h c0) 0
    simp [exOne] at this
end GroundTheory.Heights₂.Heights.EffectiveHS
