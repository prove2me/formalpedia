-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:33:49.64086+00:00
-- url     : https://prove2.me/submissions/92802688-a6b4-4bba-b16e-26c7dd3cbdbd

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Theorems.hex_bc.hex_bc.Thm_GlobalTheory_RingIface_fontaineTheta_algebraMap
import Theorems.hex_66.hex_c3.Thm_ThetaAlgebraMap_Bridge_fontaineTheta_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecEx
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.SecEx
theorem _root_.solution (a : Per.Ainf l) : Per.θP l (algebraMap _ _ a) = (Per.θ l a : ℂ_[l]) :=
  GlobalTheory.RingIface.fontaineTheta_algebraMap l a
end GlobalTheory.MemLoc.SecEx
