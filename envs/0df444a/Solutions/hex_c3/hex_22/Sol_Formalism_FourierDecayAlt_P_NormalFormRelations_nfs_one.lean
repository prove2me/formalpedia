-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:36:16.729607+00:00
-- url     : https://prove2.me/submissions/e37db694-4271-4316-b9bb-3fdeaa2933e1

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_96.hex_ad.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_gen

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
variable {L : LevelData A r} {B : Subalgebra ℂ A}
omit [StarRing A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {P : A} {b : A} (hb : b ∈ B) {X : A} (hX : X ∈ hats L) : b * P * X ∈ NFs L B P 1 := by
  have := nfs_gen (L := L) (P := P) hb (h := [X]) rfl (by simpa using hX)
  simpa using this
end Formalism.FourierDecayAlt.P.NormalFormRelations
