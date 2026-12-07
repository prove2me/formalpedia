-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpanK.finite_mulSupport_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:55:30.584576+00:00
-- url     : https://prove2.me/submissions/50019f33-5d53-4892-9cfa-6fd8afb30e6c

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
import Theorems.hex_05.hex_ee.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_norm_le_one_of_mem
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Automorphic_Reduction_norm_le_one_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.GaugeSpanK
theorem _root_.solution (y : FiniteAdeleRing (𝓞 K) K) :
    (Function.mulSupport fun v : PlK K => max ‖y v‖ 1).Finite := by
  have h : ∀ᶠ v : PlK K in cofinite, max ‖y v‖ 1 = 1 := by
    filter_upwards [y.2] with v hv
    exact max_eq_right (norm_le_one_of_mem hv)
  exact Filter.eventually_cofinite.1 h
end GlobalTheory.CompanionTheory.GaugeSpanK
