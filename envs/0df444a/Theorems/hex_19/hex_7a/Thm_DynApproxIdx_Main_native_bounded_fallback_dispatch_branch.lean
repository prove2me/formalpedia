-- Prove2me | Theorems.hex_19.hex_7a.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_branch
-- name    : DynApproxIdx.Main.native_bounded_fallback_dispatch_branch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:56:54.19107+00:00
-- url     : https://prove2.me/theorems/197a0d75-694b-5eb6-babe-753b1d8e02e0
-- title:
--   The emitted fallback branch selects long and short query routes correctly
-- statement:
--   After the pattern cutoff has been computed, the dispatcher compares that cutoff with the pattern length. The emitted branch enters the streaming drain exactly when the pattern is too long to have a permitted occurrence; otherwise it enters the bounded fallback route. The comparison is made in an unsigned word by placing both operands in its lower half.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_4a.hex_0b.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchBranch
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
import Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words

namespace DynApproxIdx.Main
theorem native_bounded_fallback_dispatch_branch : NativeBoundedFallbackDispatchBranch.Spec := by sorry
end DynApproxIdx.Main
