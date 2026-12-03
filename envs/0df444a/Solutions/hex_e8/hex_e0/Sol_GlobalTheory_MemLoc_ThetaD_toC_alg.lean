-- Prove2me | solution 1 for GlobalTheory.MemLoc.ThetaD.toC_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:33:12.470659+00:00
-- url     : https://prove2.me/submissions/bdf8bcb2-1f29-44e1-a607-cc09acfe6f66

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Theorems.hex_4b.hex_36.Thm_CrisToComplexAlgebra_Bridge_toC_alg
import Theorems.hex_01.hex_e4.Thm_GlobalTheory_RingIface_toC_alg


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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ThetaD
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.ThetaD
theorem _root_.solution (x : Per.OC l) : Per.toC l (algebraMap _ _ x) = (x : ℂ_[l]) :=
  GlobalTheory.RingIface.toC_alg l x
end GlobalTheory.MemLoc.ThetaD
