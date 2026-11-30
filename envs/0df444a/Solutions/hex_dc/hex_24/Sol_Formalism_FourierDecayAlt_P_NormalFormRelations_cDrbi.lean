-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.cDrbi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:50:20.121437+00:00
-- url     : https://prove2.me/submissions/65028185-92ab-447d-b7c9-5c8ce95dd583

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_03.hex_0d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_clProd
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi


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
theorem _root_.solution : L.Drbi ∈ Subring.closure L.fns := clProd L _ (m_cbi L)
end Formalism.FourierDecayAlt.P.NormalFormRelations
