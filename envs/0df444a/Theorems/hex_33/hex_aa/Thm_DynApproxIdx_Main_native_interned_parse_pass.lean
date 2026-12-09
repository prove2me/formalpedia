-- Prove2me | Theorems.hex_33.hex_aa.Thm_DynApproxIdx_Main_native_interned_parse_pass
-- name    : DynApproxIdx.Main.native_interned_parse_pass
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:07:50.145384+00:00
-- url     : https://prove2.me/theorems/33aa848f-791a-5e6a-b548-2a8ab840c98b
-- title:
--   Word-RAM recompression produces the canonical symbolic pass and its exact original-letter metrics
-- statement:
--   The native procedure consumes the changed tokens with their canonical identifiers, raw widths, and current partition bits. It computes exactly RunCompress or HalfCompress, extends the same symbolic vocabulary to all output IDs, and writes each original-letter spelling length into its compact row. Inserting m changed tokens uses O(m log²(N+2)) instructions and arena words, where N is the old dictionary population plus m. No random word or external stream is consumed by the fixed command. The physical result includes its persistent dictionary root, descriptor range, and explicit frame, program-counter, and prefix support-space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded-word execution of locally maintained recompression passes.

import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeInternedParsePass

theorem native_interned_parse_pass : NativeInternedPassSpec ∧ RawInternedPassSpec := by sorry
end DynApproxIdx.Main
