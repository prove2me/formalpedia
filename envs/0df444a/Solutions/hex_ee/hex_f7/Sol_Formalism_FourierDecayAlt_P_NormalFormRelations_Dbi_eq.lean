-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.Dbi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:15:41.300095+00:00
-- url     : https://prove2.me/submissions/7323f330-5f95-4e44-baf5-93a18902461e

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_99.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDbi
import Theorems.hex_c8.hex_d5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_D_Di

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
theorem _root_.solution : L.D * L.Dbi * L.Di = L.Dbi := by
  rw [mul_assoc, (cl_comm L (cDbi L) (cDi L)).eq, ← mul_assoc, D_Di, one_mul]
end Formalism.FourierDecayAlt.P.NormalFormRelations
