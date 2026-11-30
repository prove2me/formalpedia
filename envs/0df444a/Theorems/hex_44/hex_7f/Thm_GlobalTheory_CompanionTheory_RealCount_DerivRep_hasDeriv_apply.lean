-- Prove2me | Theorems.hex_44.hex_7f.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_hasDeriv_apply
-- name    : GlobalTheory.CompanionTheory.RealCount.DerivRep.hasDeriv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:19.788398+00:00
-- url     : https://prove2.me/theorems/447fef95-05e2-5343-9b57-21a262802c72
-- title:
--   Deriv Rep: has Deriv apply
-- statement:
--   The Deriv Rep construction uses the has Deriv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L180-L182

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}

theorem GlobalTheory.CompanionTheory.RealCount.DerivRep.hasDeriv_apply (hρ : Continuous ρ) (X : (Mn n)) (hX : Xᴴ = -X) (w : H) :
    HasDerivAt (fun t : ℝ => ρ (eU X hX t) w) (dA ρ X hX w) 0 := by sorry
