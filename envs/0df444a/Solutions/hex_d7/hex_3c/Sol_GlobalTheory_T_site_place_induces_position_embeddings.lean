-- Prove2me | solution 1 for GlobalTheory.T.site_place_induces_position_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:28.789194+00:00
-- url     : https://prove2.me/submissions/8c5168c4-d3ef-477c-a406-8bfe303bbdff

import Mathlib
import Definitions.hex_86.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddings
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_ee.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddingsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_dd.hex_fc.Thm_GlobalTheory_TwV_pos_at_site


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => S.Pos) := by
  first | exact @GlobalTheory.TwV.pos_at_site | exact GlobalTheory.TwV.pos_at_site | (intros; apply GlobalTheory.TwV.pos_at_site <;> assumption)
end _root_.GlobalTheory.T
