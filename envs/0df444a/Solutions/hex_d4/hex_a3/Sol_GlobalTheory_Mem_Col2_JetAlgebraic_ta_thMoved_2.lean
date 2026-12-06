-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.JetAlgebraic.ta_thMoved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:31.589739+00:00
-- url     : https://prove2.me/submissions/16247a7b-6295-402b-925a-d81084fc7b86

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficient
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Theorems.hex_08.hex_a4.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_thZero_coefIn
import Theorems.hex_ba.hex_f4.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_sd_std
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_la_le_sat
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_iop
import Theorems.hex_8b.hex_78.Thm_GlobalTheory_AlgTranslate_coefIn_translate
import Theorems.hex_e1.hex_cd.Thm_GlobalTheory_FinWeil_RatTransl_sd_std
import Theorems.hex_ee.hex_74.Thm_GlobalTheory_FinWeil_Vacuum_sd_std
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_FourthRootStd_stdOK
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_ThetaAlgebraic_Good_iop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetAlgebraic
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
variable {N N' : ℕ}
namespace GlobalTheory.Mem.Col2.JetAlgebraic
theorem _root_.solution (hC : Crv D cc δ) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hL : SD D L) (hL' : SD D L') : TA cc δ (B.thMoved N N' L L') := by
  have hm := WeilVac.thZero_mem B (GlobalTheory.FourthRootStd.stdOK B hC.1 hC.2) N N'
  have h0 : TA cc δ (B.thZero N N') := ⟨hm.1, fun x hx =>
    GlobalTheory.AlgTranslate.coefIn_translate D cc δ hC N N' _ _ (sd_std D N) (sd_std D N') _ hm (thZero_coefIn B hC N N') x hx⟩
  exact (h0.iop hC _ _ (la_le_sat hC hL (sd_std D N'))).iop hC _ _ (la_le_sat hC hL hL')
end GlobalTheory.Mem.Col2.JetAlgebraic
