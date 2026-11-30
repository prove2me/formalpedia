-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.cWi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:23.706246+00:00
-- url     : https://prove2.me/submissions/22c9791f-3406-4dc4-8c3e-907841df3949

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38
import Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
import Theorems.hex_74.hex_1d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGG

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
theorem _root_.solution : L.GG * L.ζi * L.ζbi ∈ Subring.closure L.fns :=
  Subring.mul_mem _ (Subring.mul_mem _ (cGG L) (cζi L)) (cζbi L)
end Formalism.FourierDecayAlt.P.NormalFormRelations
