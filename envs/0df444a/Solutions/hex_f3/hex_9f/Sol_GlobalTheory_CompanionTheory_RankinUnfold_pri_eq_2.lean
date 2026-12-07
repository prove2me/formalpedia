-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinUnfold.pri_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:34:03.408004+00:00
-- url     : https://prove2.me/submissions/a737c7a2-b2f7-43ad-a94e-f9617366bd85

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution (α : ℚˣ) : pri α = IdeleGroup.diagonal ℚ α := by
  rfl
end GlobalTheory.CompanionTheory.RankinUnfold
