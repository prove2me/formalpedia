-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.cW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:12.320304+00:00
-- url     : https://prove2.me/submissions/ee76477e-94ce-430b-83d5-c80e6a67b8da

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_2d.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_b_49eb7baf2e25
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi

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
omit [StarRing A]
variable (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution : L.ζ * L.ζb * L.GGi ∈ Subring.closure L.fns :=
  Subring.mul_mem _ (Subring.mul_mem _ (cζ L) (cζb L)) (cGGi L)
end Formalism.FourierDecayAlt.P.NormalFormRelations
