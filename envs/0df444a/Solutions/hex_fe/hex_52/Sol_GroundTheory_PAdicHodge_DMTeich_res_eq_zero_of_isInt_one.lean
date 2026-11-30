-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.res_eq_zero_of_isInt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:00.065847+00:00
-- url     : https://prove2.me/submissions/3db54033-05e3-4476-965e-664b36ba000a

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_f8.hex_6c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mono
import Theorems.hex_bc.hex_e0.Thm_GroundTheory_PAdicHodge_DMTeich_res_eq_zero_iff
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} (ha : IsInt U 1 a) : res U a = 0 :=
  (res_eq_zero_iff (ha.mono zero_le_one)).mpr ha
end GroundTheory.PAdicHodge.DMTeich
