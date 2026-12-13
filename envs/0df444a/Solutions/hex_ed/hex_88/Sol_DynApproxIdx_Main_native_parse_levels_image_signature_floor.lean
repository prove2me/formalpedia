-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_image_signature_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:30:42.689432+00:00
-- url     : https://prove2.me/submissions/67d7830c-704c-40e7-a238-cb4652387b07

import Definitions.hex_38.hex_50.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureFloor
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

open DynApproxIdx.Main FixedScaleController DirectoryParseRepair NativeParseLevels NativeTreeNodesDone
open NativeParseLevelsImageSignatureFloor SignatureArena SignatureProvenance

theorem solution : NativeParseLevelsImageSignatureFloor.Spec := by
  intro ops arenas D H top U rows xs dones decs names s image high j hj p hp
  let a := arenaAt ops arenas j
  let done := doneAt ops dones j
  rcases image.levels j hj with
    ⟨_, _, _, _, _, _, _, _, _, _, placed, healthy, rootReady, _, _⟩
  have hDone : p ∈ done :=
    native_tree_nodes_placed (NativeParseInfo.kind (ops j)) a top done s
      (rowAddress D j) (xs j) healthy rootReady placed p hp
  have hSource := high (NativeParseInfo.kind (ops j)) p hDone
  have hDirectory : 160 ≤ D := image.directory
  unfold DirectoryParseRepair.minSource at hSource
  omega
