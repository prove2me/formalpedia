-- Prove2me | solution 1 for GlobalTheory.TwV.scal_at_site
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:04:15.169482+00:00
-- url     : https://prove2.me/submissions/2ae0f8ad-df14-4875-955a-109a94b8e295

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissibleStatement
import Definitions.hex_86.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddings
import Definitions.hex_80.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesScalarBoundedOfPosPairStatement
import Definitions.hex_aa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesScalarPowIntegral
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_T_kernelSite_latticeTuplePairs_admissible
import Theorems.hex_34.hex_92.Thm_GlobalTheory_T_thetaSeries_scalar_bounded_of_pos_pair
import Theorems.hex_dd.hex_fc.Thm_GlobalTheory_TwV_pos_at_site
import Theorems.hex_ff.hex_1e.Thm_PI_GoodTwo_IsogenyReduction_alg
import Theorems.hex_b1.hex_21.Thm_PI_WADVR_Sm_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Scal) := by
  intro D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X _ std t J S hd
  exact GlobalTheory.T.thetaSeries_scalar_bounded_of_pos_pair S hd ⟨J.alg0, J.alg⟩ (pos_at_site S) (GlobalTheory.T.kernelSite_latticeTuplePairs_admissible S hd)
end GlobalTheory.TwV
