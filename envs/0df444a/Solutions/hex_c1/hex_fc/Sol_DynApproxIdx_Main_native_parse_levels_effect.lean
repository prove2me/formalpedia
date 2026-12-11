-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_effect
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T13:31:19.10332+00:00
-- url     : https://prove2.me/submissions/2abde36c-81b8-4537-b37b-affca84479b4

import Definitions.hex_fb.hex_f5.Def_DynApproxIdx_Main_NativeParseLevelsEffect
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame
import Theorems.hex_3b.hex_bd.Thm_DynApproxIdx_Main_native_edit_layer_bridge

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsEffect
open DynApproxIdx.Main.NativeParseLevels (Image arenaAt)
open DynApproxIdx.Main.DirectoryParseRepair (minSource highReady)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
open DynApproxIdx.Main.TemporarySideJournal (observe)

 theorem solution : NativeParseLevelsEffect.Spec := by
  intro w N pc p W cache P ω c bodyIn cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done
    ops arenas D H U rows xs dones decs names j hi dec name
  dsimp only
  intro image scanFrame ready separated hj mode arena pass layers table row old cursor room uhi scale bases
    oldwin newwin hso hsn packets work journal log outcome frame faithful
  have atLayer : Image ops arenas D H p.current.top U rows xs dones decs names (observe bodyIn) := by
    apply native_parse_levels_frame ops arenas D H p.current.top U rows xs dones decs names
      (observe c) (observe bodyIn) image ready
    · intro z hD htop
      have hbase : 160 ≤ D := image.directory
      have h := scanFrame z (le_trans (by omega : 128 ≤ D) hD)
      simpa [observe, TemporarySideJournal.observe] using congrArg BitVec.toNat h
    · intro l hl q hq k hk
      have lv := image.levels l hl
      rcases lv.1 with ⟨_, lim128, limC, _⟩
      have lower : 128 ≤ base (arenaAt ops arenas l).C q+k := by
        unfold base
        omega
      have h := scanFrame (base (arenaAt ops arenas l).C q+k) lower
      simpa [observe, TemporarySideJournal.observe] using congrArg BitVec.toNat h
  have result := native_edit_layer_bridge w N pc p W cache P ω bodyIn cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done
      ops arenas D H U rows xs dones decs names j hi dec name outcome frame atLayer ready separated hj mode arena pass layers table row old cursor room uhi scale bases oldwin newwin hso hsn packets work journal log faithful
  rcases result with ⟨im, high⟩
  constructor
  · simpa [TemporarySideJournal.observe] using im
  · exact high
