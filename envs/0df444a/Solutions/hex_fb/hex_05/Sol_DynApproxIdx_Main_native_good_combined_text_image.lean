-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_combined_text_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T08:27:12.859562+00:00
-- url     : https://prove2.me/submissions/1e367a60-9aff-401f-a65f-8505cf493cf2

import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
import Theorems.hex_0d.hex_58.Thm_DynApproxIdx_Main_native_good_text_image_init
import Theorems.hex_01.hex_b5.Thm_DynApproxIdx_Main_native_good_text_image_stable
import Theorems.hex_15.hex_6e.Thm_DynApproxIdx_Main_native_good_global_dictionary_seed
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodCombinedTextImage NativeGoodTextImage NativeGoodGlobalDictionaryImage
open NativeGoodGlobalDictionarySeed NativeGoodPairedImage NativeGoodFallbackImage
open NativeParseLevelsNoLetter NativeParseLevelsFrame NativeParseLevels
open NativeDirectFixedScaleInvariant FixedScaleController DirectoryParseRepair
open NativeRunEditDirectory NativeSignatureReachabilityTransport SignatureArena
open MeasuredSpliceCompanion (base)

theorem solution : NativeGoodCombinedTextImage.StableSpec ∧ NativeGoodCombinedTextImage.InitSpec := by
  constructor
  · intro w sc M X E N C D H U σ B ops arenas es ts coins a b
      ⟨htext, top, hdict⟩ hframe
    rcases htext with ⟨paired, parseTop, rows, xs, dones, decs, names, parsed, high, represents⟩
    rcases paired with ⟨fallback, top0, rows0, xs0, dones0, decs0, names0, parsed0, high0⟩
    have memAgree : ∀ j, 128 ≤ j → j ≠ FixedScaleController.header + 2 → b j = a j := hframe
    have fallback' := (native_good_fallback_image sc M X E N C w).1 es ts coins a b fallback memAgree
    rcases parsed with ⟨⟨physical, family⟩, nonletter⟩
    have parsedBase : ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names (state a) :=
      ⟨⟨physical, family⟩, nonletter⟩
    have hD160 : 160 ≤ D := physical.directory
    let s : RangeTree.RAM.NatState := state a
    let d : RangeTree.RAM.NatState := state b
    have low : ∀ c, D ≤ c → c < parseTop → d.mem c = s.mem c := by
      intro c hD hc
      have hc160 : 160 ≤ c := le_trans hD160 hD
      have h := hframe c (by omega) (by simp [header]; omega)
      simpa [s, d, state] using congrArg BitVec.toNat h
    have hDsrc : D ≤ DirectoryParseRepair.minSource D H := by
      unfold DirectoryParseRepair.minSource
      omega
    have htopFloor : D ≤ parseTop := le_trans hDsrc physical.sourceFloor
    have comp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
        d.mem (base (arenaAt ops arenas l).C q+k) = s.mem (base (arenaAt ops arenas l).C q+k) := by
      intro l hl q hq k hk
      have lev := physical.levels l hl
      rcases lev.1 with ⟨_, lim128, limC, _⟩
      have topLimit : parseTop ≤ (arenaAt ops arenas l).limit := lev.2.1
      have base160 : 160 ≤ base (arenaAt ops arenas l).C q := by
        unfold base
        omega
      have cell128 : 128 ≤ base (arenaAt ops arenas l).C q+k := by omega
      have h := hframe (base (arenaAt ops arenas l).C q+k) cell128 (by simp [header]; omega)
      simpa [s, d, state] using congrArg BitVec.toNat h
    have parsed' := native_parse_levels_no_letter_frame ops arenas D H parseTop U rows xs dones decs names s d
      parsedBase high low comp
    have paired' : NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins b :=
      ⟨fallback', parseTop, rows, xs, dones, decs, names, parsed', high⟩
    have htopSame : (state b).mem (header + 8) = (state a).mem (header + 8) := by
      have h := hframe (header + 8) (by simp [header]) (by simp [header])
      simpa [state] using congrArg BitVec.toNat h
    have hrootSame : (state b).mem (header + 9) = (state a).mem (header + 9) := by
      have h := hframe (header + 9) (by simp [header]) (by simp [header])
      simpa [state] using congrArg BitVec.toNat h
    rcases hdict with ⟨h160, hcursor, dictionary, vocabulary, hplaced, hmodels, hfloor⟩
    have hFrames : NativeSignatureReachabilityTransport.Frames (state a).mem (state b).mem
        (SignatureProvenance.optional (state a) (header + 9) dictionary) := by
      intro p hp j hj
      have hpFloor := hfloor p hp
      have h := hframe (p + j) (by omega) (by have := hfloor p hp; simp [header]; omega)
      simpa [state] using congrArg BitVec.toNat h
    have htransport := native_transport_signature_reachable_records.2.2
        B (RangeTree.RAM.cap σ) top B top (header + 9) (header + 9)
        (state a) (state b) dictionary hplaced le_rfl le_rfl hrootSame hFrames
    have hdict' : NativeGoodGlobalDictionaryImage.Holds σ B top (state b) := by
      refine ⟨h160, htopSame.trans hcursor, dictionary, vocabulary, htransport.1, hmodels, ?_⟩
      intro i hi
      rw [htransport.2] at hi
      exact hfloor i hi
    exact ⟨⟨paired', parseTop, rows, xs, dones, decs, names, parsed', high, represents⟩, top, hdict'⟩
  · intro w sc M X E N C b power k scale R B jobs σ ops z hinit hzero hmodes hradix hfit hjobs
      halloc hrows hsource h160 htotal hcoin hcap
    have htext := native_good_text_image_init w sc M X E N C b power k scale R B jobs ops z
      hinit hzero hmodes hradix hfit hjobs halloc hrows hsource htotal hcoin
    have hdict := native_good_global_dictionary_seed w b power k scale σ z hinit
    have hdict' : NativeGoodGlobalDictionaryImage.Holds σ (FixedScaleController.arenaSize b power scale)
        (FixedScaleController.firstSource b scale) (state z.mem) := by
      rcases hdict with ⟨hcursor, hroot, hradix', hplaced, hmodels, hfloor⟩
      refine ⟨h160, ?_, none, [], ?_, ?_, ?_⟩
      · simpa [state, FixedScaleController.observe] using hcursor
      · simpa [SignatureArena.optionPlaced, state, FixedScaleController.observe] using hplaced
      · exact hmodels
      · intro i hi
        simpa [state, FixedScaleController.observe] using hfloor i hi
    exact ⟨htext, FixedScaleController.firstSource b scale, hdict'⟩
