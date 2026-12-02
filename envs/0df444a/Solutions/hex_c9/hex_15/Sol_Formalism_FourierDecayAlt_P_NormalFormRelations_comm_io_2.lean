-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.comm_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:42.779009+00:00
-- url     : https://prove2.me/submissions/625397e1-28f0-4f59-9b13-681bf7ee9cd8

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_f9.hex_95.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul_apply
import Theorems.hex_ad.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mul_io_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
omit [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {x : A} {M : SlopeTestRemainingChoices S A} (h : ∀ i j, Commute (M i j) x) : M * io x = io x * M := by
  ext i j
  rw [io_mul_apply, mul_io_apply, (h i j).eq]
end Formalism.FourierDecayAlt.P.NormalFormRelations
