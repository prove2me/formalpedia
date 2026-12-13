-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_concrete_ready_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T10:23:30.004317+00:00
-- url     : https://prove2.me/submissions/47f8b1a2-990b-4212-a58a-e2a4a8ef07ae

import Definitions.hex_88.hex_c0.Def_DynApproxIdx_Main_NativeGoodScheduledConcreteReadyAfterOld
import Theorems.hex_3c.hex_63.Thm_DynApproxIdx_Main_native_good_scheduled_old_start_capacity

open DynApproxIdx.Main
open NativeGoodScheduledConcreteReadyAfterOld NativeGoodScheduledOldStartCapacity
open NativeExecuteEditLayer NativeExecutePatchPair NativeGoodFallbackPatchBankWindow
open NativeNumericBatch OrderedNameTable NumericParsePass NativePatchEmission NativeNumericFormation

theorem solution : NativeGoodScheduledConcreteReadyAfterOld.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c
    words start root' L' g d p hs hbase hp hraw hH hpower hscale htop hready hpub hNext
    hOldText hNewSize hedge hPlan hPhysical
  have hCapacity := native_good_scheduled_old_start_capacity b s power σ B top root H
    rawOld rawNew fallbackU e x y w side t L c words start root' L' g d
    hs hbase hp hraw hH hpower hscale htop hready hpub hNext hOldText hNewSize hedge
  intro j hj hFrame
  rcases hPlan j hj with ⟨he, hx, hy, hU, hphase, hbank, hradix⟩
  have hCap := hCapacity j hj (p j) he hx hy hU hphase hbank
  have hPhys := hPhysical j hj (words j) (start j) (root' j) (L' j) (g j) (d j)
    (hpub j hj) (by simpa [hx] using hFrame)
  rcases hPhys with ⟨hSource, hTop, hInput, hSpells, hLower, hUpper, hWidth, hSide, hSeparated⟩
  rcases hpub j hj with ⟨_, _, hModel, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let t' := (pack (t j) ((x j).rows (e j) (side j))).2
  have hModel' : models t' (L' j) := by simpa [t'] using hModel
  have hSource' : 157 < (y j).source := by simpa [hy] using hSource
  have hInput' : NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) B (top+words j)
      (y j).limit (y j).middle (y j).source (root' j) .new (w j) (side j)
      (e j).mode (e j).lower (e j).upper (y j).ids t' (SignatureArena.observe (d j)) := by
    simpa [he, hy, hradix, t', NativeExecuteEditLayer.Plan.right,
      NativeEmitParentPatch.window] using hInput
  have hSpells' : spells (L' j) (y j).ids (y j).text := by simpa [hy] using hSpells
  have hLower' : edgeMatches (L' j) (e j).lower (e j).left := by simpa [he] using hLower
  have hUpper' : edgeMatches (L' j) (e j).upper (e j).right := by simpa [he] using hUpper
  have hSide' : (e j).mode = Pass.pairs → ∀ i a, (L' j)[i]? = some a →
      (side j i = true ↔ a ∈ (e j).side) := by simpa [he] using hSide
  have hReady : Ready σ B (top+words j) (root' j) .new (e j) (y j)
      (w j) (side j) t' (L' j) (d j) := by
    exact ⟨hSource', hTop, hInput', hModel', hSpells', hLower', hUpper', hWidth, hSide'⟩
  exact ⟨hReady, hCap, by simpa [he, hx, hy] using hSeparated⟩
