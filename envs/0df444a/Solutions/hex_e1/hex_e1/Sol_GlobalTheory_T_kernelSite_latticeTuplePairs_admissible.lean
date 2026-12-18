-- Prove2me | solution 1 for GlobalTheory.T.kernelSite_latticeTuplePairs_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:29:47.787715+00:00
-- url     : https://prove2.me/submissions/45dca1f9-441f-4e39-b8cc-50c5a086422a

import Mathlib
import Definitions.hex_7f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissible
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissibleStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_pairOK_allSites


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
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair) := by
  first | exact @GlobalTheory.pairOK_allSites | exact GlobalTheory.pairOK_allSites | (intros; apply GlobalTheory.pairOK_allSites <;> assumption)
end _root_.GlobalTheory.T
