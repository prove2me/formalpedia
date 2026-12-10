-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.finrank_delSqZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:50.619416+00:00
-- url     : https://prove2.me/submissions/350a5fd9-72f2-4722-8661-4b78b04c3d68

import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Theorems.hex_fe.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_LemB_finrank_weylZ
import Theorems.hex_93.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_natW_anti
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open MvPolynomial
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution {N : ℕ} (lam : Formalism.BasicNotions.DomWeight N) :
    Module.finrank ℤ (Formalism.BasicNotions.delSq ℤ N lam) = Nat.card (Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) :=
  finrank_weylZ lam.natW (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_natW_anti lam)
end Formalism.L2.GlobalTheoryTheory.LemB
