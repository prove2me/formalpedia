-- Prove2me | solution 1 for Formalism.L2.S.Pv.ConvG.lint_GG_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:55.979095+00:00
-- url     : https://prove2.me/submissions/8712fa2f-6ef4-41c2-b593-b2070793f5cc

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGGG
import Definitions.hex_7d.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SchurTensInst
import Definitions.hex_21.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSWire
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_25.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_LintegralFintypeProd
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGGlob
import Theorems.hex_b5.hex_8b.Thm_Formalism_L2_S_Pv_ConvG_phiGG_eq
import Theorems.hex_a6.hex_0d.Thm_Formalism_L2_S_Pv_ConvG_measurable_phiV
import Theorems.hex_1f.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_lintegral_pi_prod
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.ConvG
theorem _root_.solution (u u' : D.what₂.Word) (γ : X.B.I.Ginf) :
    ∫⁻ x, ∫⁻ y, PhiGG X.B.σs (X.B.tens X.B.w) (X.Wu u) (X.Wu u') γ x y
        ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
      ∏ v, ∫⁻ a, ∫⁻ b, phiV X u u' γ v a b ∂(Formalism.REAL.muG (X.B.I.ε v)) ∂(Formalism.REAL.muG (X.B.I.ε v)) := by
  have hm := measurable_phiV X u u' γ
  have h1 : ∀ x : X.B.I.Ginf, ∫⁻ y, PhiGG X.B.σs (X.B.tens X.B.w) (X.Wu u) (X.Wu u') γ x y
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
        ∏ v, ∫⁻ b, phiV X u u' γ v (x v) b ∂(Formalism.REAL.muG (X.B.I.ε v)) := by
    intro x
    simp_rw [phiGG_eq X u u' γ x]
    exact Formalism.L2.SG.RealObj.InfCut.ProductExactness.PiM.lintegral_pi_prod (fun v => Formalism.REAL.muG (X.B.I.ε v))
      (fun v b => phiV X u u' γ v (x v) b) (fun v => (hm v).comp measurable_prodMk_left)
  simp_rw [h1]
  exact Formalism.L2.SG.RealObj.InfCut.ProductExactness.PiM.lintegral_pi_prod (fun v => Formalism.REAL.muG (X.B.I.ε v))
    (fun v a => ∫⁻ b, phiV X u u' γ v a b ∂(Formalism.REAL.muG (X.B.I.ε v))) (fun v => (hm v).lintegral_prod_right')
end Formalism.L2.S.Pv.ConvG
