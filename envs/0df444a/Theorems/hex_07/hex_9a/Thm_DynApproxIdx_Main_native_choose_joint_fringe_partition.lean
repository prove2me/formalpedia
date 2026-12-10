-- Prove2me | Theorems.hex_07.hex_9a.Thm_DynApproxIdx_Main_native_choose_joint_fringe_partition
-- name    : DynApproxIdx.Main.native_choose_joint_fringe_partition
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:52:47.232604+00:00
-- url     : https://prove2.me/theorems/079a9e18-c9a1-5d24-b60e-30211e7f3c5a
-- title:
--   Choose one partition for two neighboring fringe jobs
-- statement:
--   Both compact jobs use a common finite canonical partition. The first job’s selected choices agree with the final shared choices, and the second job uses the extended query-side cache.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of physically sampled substring fringes.

import Definitions.hex_42.hex_44.Def_DynApproxIdx_Main_NativeJointFringePartition

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeJointFringePartition

theorem native_choose_joint_fringe_partition : NativeJointFringePartition.Spec := by sorry
end DynApproxIdx.Main
