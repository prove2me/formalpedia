-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.central_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:27.277603+00:00
-- url     : https://prove2.me/submissions/32607a5e-0a3c-4a7c-b8ba-f1b15f8479d4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
import Theorems.hex_a8.hex_0c.Thm_GlobalTheory_CompanionTheory_RankinUnfold_central_diagonal_commute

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
theorem _root_.solution {H : G2 → ℂ} (hc : CInv H) (x : 𝔸[ℚ]) (a z : Jd) (κ : G2) :
    H (pt x a z κ) = H (uni2 x * dg2 a 1 * κ) := by
  have h1 : pt x a z κ = (uni2 x * dg2 a 1 * dg2 z z) * κ := rfl
  rw [h1, central_diagonal_commute z (uni2 x * dg2 a 1), mul_assoc]
  exact hc z _
end GlobalTheory.CompanionTheory.RankinUnfold
