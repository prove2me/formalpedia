-- Prove2me | solution 1 for Mata2024.Bridges.terminalRewardFromIntegrableVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:47:14.08814+00:00
-- url     : https://prove2.me/submissions/81e71311-7a1b-4005-b366-5b163a918776

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a x : ℝ) (π : Policy Ω) (w : ℝ→ℝ) (G : Ω×ℝ→ℝ) (hmG : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      G (ω,t) = Real.exp (-a*t)*w (reserve M x π t.toNNReal ω))
    (hI : Integrable G (P.prod (volume.restrict (Ici (0:ℝ))))) :
    terminalReward M a x π w = (fullOccupation M a x π w : EReal) := by
  let μ := volume.restrict (Ici (0 : ℝ))
  have hRp : (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
      (Real.exp (-a*t) * w (reserve M x π t.toNNReal ω)) ∂volume ∂P) =
      ∫⁻ p, ENNReal.ofReal (G p) ∂(P.prod μ) := by
    rw [lintegral_prod (fun z => ENNReal.ofReal (G z)) (ENNReal.measurable_ofReal.comp hmG).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hG] with ω ho
    exact lintegral_congr_ae (ho.mono (fun _ hw => congrArg ENNReal.ofReal hw.symm))
  have hRm : (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
      (-(Real.exp (-a*t) * w (reserve M x π t.toNNReal ω))) ∂volume ∂P) =
      ∫⁻ p, ENNReal.ofReal (-G p) ∂(P.prod μ) := by
    rw [lintegral_prod (fun z => ENNReal.ofReal (-G z)) (ENNReal.measurable_ofReal.comp hmG.neg).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hG] with ω ho
    exact lintegral_congr_ae (ho.mono (fun _ hw => congrArg (fun u : ℝ => ENNReal.ofReal (-u)) hw.symm))
  have he : fullOccupation M a x π w = ∫ p,G p ∂(P.prod μ) := by
    rw [integral_prod _ hI]
    unfold fullOccupation occupation
    simp only [WithTop.coe_lt_top,if_true]
    apply integral_congr_ae
    filter_upwards [hG] with ω ho
    exact integral_congr_ae (ho.mono (fun _ h => h.symm))
  have hNeg : (∫⁻ p,ENNReal.ofReal (-G p) ∂P.prod μ) ≠ ⊤ := hI.neg.lintegral_lt_top.ne
  rw [terminalReward,hRp,hRm,he,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI,
    EReal.coe_sub,EReal.coe_ennreal_toReal hI.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hNeg]
