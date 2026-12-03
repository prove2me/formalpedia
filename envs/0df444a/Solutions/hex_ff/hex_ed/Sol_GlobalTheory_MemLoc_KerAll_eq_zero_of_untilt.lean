-- Prove2me | solution 1 for GlobalTheory.MemLoc.KerAll.eq_zero_of_untilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:46:36.986314+00:00
-- url     : https://prove2.me/submissions/fc3150c1-f39a-42df-aa53-ec23eb27de8c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Theorems.hex_b2.hex_1e.Thm_GlobalTheory_MemLoc_KerAll_mk_rootT
import Theorems.hex_56.hex_d3.Thm_GlobalTheory_MemLoc_KerAll_rootT_pow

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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.KerAll
open Ideal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.KerAll
theorem _root_.solution {x : Per.Fl l} (h : x.untilt = 0) : x = 0 := by
  refine Perfection.ext fun n => ?_
  change PreTilt.coeff n x = PreTilt.coeff n 0
  have : rootT x n = 0 := pow_eq_zero_iff (pow_ne_zero n hl.out.ne_zero) |>.1 (by rw [rootT_pow, h])
  rw [← mk_rootT, this, map_zero, map_zero]
end GlobalTheory.MemLoc.KerAll
