-- Prove2me | solution 1 for GlobalTheory.SeeSaw.ChainIdeals.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T05:01:59.194908+00:00
-- url     : https://prove2.me/submissions/e622bcfd-a620-47e7-b23c-815968c3e192

import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_4c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainFractionalIdealRelations
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_SeeSaw_ChainIdeals_host_ne_zero
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a2.hex_2b.Thm_GlobalTheory_SeeSaw_cI_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.ChainIdeals
namespace GlobalTheory.SeeSaw.ChainIdeals
theorem _root_.solution (D : D7) {j : ℕ} (h : j + 1 + 1 ≤ D.R.m) :
    D.host.AA⁻¹ * (dI D * cI D j) = D.host.AA * cI D (j + 1 + 1) ∧
    D.host.AA⁻¹ * (dI D * cI D j) = FractionalIdeal.spanSingleton _ D.host.xi0 * D.host.AAbar * cI D j := by
  obtain ⟨-, hA, hB, -⟩ := host_ne_zero D
  have e1 : D.host.AA⁻¹ * (dI D * cI D j) = FractionalIdeal.spanSingleton _ D.host.xi0 * D.host.AAbar * cI D j := by
    rw [dI]
    calc D.host.AA⁻¹ * (FractionalIdeal.spanSingleton _ D.host.xi0 * D.host.AA * D.host.AAbar * cI D j)
        = (D.host.AA⁻¹ * D.host.AA) * (FractionalIdeal.spanSingleton _ D.host.xi0 * D.host.AAbar * cI D j) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hA, one_mul]
  refine ⟨?_, e1⟩
  rw [e1]
  have hs := cI_step D h
  calc FractionalIdeal.spanSingleton _ D.host.xi0 * D.host.AAbar * cI D j
      = D.host.AAbar * (FractionalIdeal.spanSingleton _ D.host.xi0 * cI D j) := by ring
    _ = D.host.AAbar * (D.host.AA * D.host.AAbar⁻¹ * cI D (j + 1 + 1)) := by rw [hs]
    _ = (D.host.AAbar * D.host.AAbar⁻¹) * (D.host.AA * cI D (j + 1 + 1)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hB, one_mul]
end GlobalTheory.SeeSaw.ChainIdeals
