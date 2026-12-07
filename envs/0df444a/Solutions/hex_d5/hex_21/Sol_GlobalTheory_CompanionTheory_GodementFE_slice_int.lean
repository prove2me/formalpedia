-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.slice_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:30.699061+00:00
-- url     : https://prove2.me/submissions/7b40a8e6-0783-4c30-b842-7fc48f1f3cfd

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_d9.hex_f8.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_slice
import Theorems.hex_9a.hex_22.Thm_GlobalTheory_CompanionTheory_GodementFE_schw_bound
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x : ℂ) : Integrable fun u : ℂ => f ![x, u] := by
  obtain ⟨C, hC, hb⟩ := schw_bound f
  refine (dd_sq_int.const_mul (C * dd x)).mono' (continuous_slice f x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  calc ‖f ![x, u]‖ ≤ C * (dd x * dd u ^ 2) := hb x u
    _ = _ := by ring
end GlobalTheory.CompanionTheory.GodementFE
