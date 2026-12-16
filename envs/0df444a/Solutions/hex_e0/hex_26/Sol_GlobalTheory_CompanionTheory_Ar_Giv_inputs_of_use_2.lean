-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Giv.inputs_of_use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:50:08.170421+00:00
-- url     : https://prove2.me/submissions/f4acfd11-5524-4c03-b3b4-bed75d3c6c62

import Mathlib
import Definitions.hex_8c.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_HsLinksOfUse
import Definitions.hex_6a.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackInputsOfStatements
import Definitions.hex_5f.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_InputsOfUse
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degree_of_system
import Theorems.hex_0a.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fibreDim
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_use
import Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_lineFibre_holds
import Theorems.hex_98.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_metricLocal
import Theorems.hex_8b.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_fibreDim
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_T_convergence_rate_statement_holds
import Theorems.hex_95.hex_6d.Thm_GlobalTheory_T_convergence_statement_holds
import Theorems.hex_cd.hex_41.Thm_GlobalTheory_T_global_regularization_statement_holds
import Theorems.hex_fa.hex_d5.Thm_GlobalTheory_T_kleiman_nef_criteria_hold
import Theorems.hex_eb.hex_d2.Thm_GlobalTheory_T_projection_formula_of_arith_system
import Theorems.hex_4c.hex_09.Thm_GlobalTheory_T_pullback_statement_holds
import Theorems.hex_22.hex_99.Thm_GlobalTheory_T_rationality_of_resolution_statement
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_T_resolution_exists_of_resolution_statement
import Theorems.hex_cf.hex_af.Thm_GlobalTheory_T_signed_convergence_statement_holds
import Theorems.hex_41.hex_17.Thm_GlobalTheory_T_siu_inequality_integral_holds
import Theorems.hex_4f.hex_d9.Thm_GlobalTheory_T_uniform_integrability_statement_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution :
    ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ResK.ResKStatement → GlobalTheory.CompanionTheory.Ar.PB.Inputs := by
  intro hII hU hBig hRes
  exact ⟨⟨GlobalTheory.T.convergence_statement_holds, GlobalTheory.T.signed_convergence_statement_holds, GlobalTheory.T.convergence_rate_statement_holds, GlobalTheory.T.uniform_integrability_statement_holds, GlobalTheory.T.pullback_statement_holds, GlobalTheory.T.global_regularization_statement_holds⟩,
    ⟨GlobalTheory.T.resolution_exists_of_resolution_statement hRes, degree_of_system hII, (hsLinks_of_use hU hBig).1⟩,
    ⟨GlobalTheory.T.rationality_of_resolution_statement hRes, metricLocal⟩,
    ⟨GlobalTheory.T.projection_formula_of_arith_system hII, lineFibre_holds, fibreDim⟩,
    ⟨GlobalTheory.T.kleiman_nef_criteria_hold.1, GlobalTheory.T.kleiman_nef_criteria_hold.2, GlobalTheory.T.siu_inequality_integral_holds⟩⟩
end GlobalTheory.CompanionTheory.Ar.Giv
