-- Prove2me | Theorems.hex_09.hex_38.Thm_DynApproxIdx_Main_native_scheduled_paired_arena_charge
-- name    : DynApproxIdx.Main.native_scheduled_paired_arena_charge
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:10:35.728812+00:00
-- url     : https://prove2.me/theorems/09381967-81c8-5327-9dfa-fda0a477b269
-- title:
--   The complete paired parse schedule fits the fixed-scale arena
-- statement:
--   Given valid ready windows over a hierarchy, sequential old-side table publication, linear bounds on patch text, one-symbol boundary contexts, an initial dictionary count of at most 8*s, and a hierarchy height at most 6(b+16)s, the sum of all old and new window charges is at most 68 times the fixed-scale arena size when its exponent is at least 10b+100.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the Prove2Me scheduled paired-window charge envelope and native_scheduled_charge_fits_arena.

import Definitions.hex_75.hex_66.Def_DynApproxIdx_Main_NativeScheduledPairedArenaCharge
import Theorems.hex_01.hex_0f.Thm_DynApproxIdx_Main_native_scheduled_paired_window_charge_envelope
import Theorems.hex_be.hex_0d.Thm_DynApproxIdx_Main_native_scheduled_charge_fits_arena

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable NativeScheduledPairedWindowChargeEnvelope NativeScheduledChargeFitsArena NativeScheduledPairedArenaCharge

theorem native_scheduled_paired_arena_charge : NativeScheduledPairedArenaCharge.Spec := by sorry
end DynApproxIdx.Main
