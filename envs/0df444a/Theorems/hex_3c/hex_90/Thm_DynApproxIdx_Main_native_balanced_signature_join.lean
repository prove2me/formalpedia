-- Prove2me | Theorems.hex_3c.hex_90.Thm_DynApproxIdx_Main_native_balanced_signature_join
-- name    : DynApproxIdx.Main.native_balanced_signature_join
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:38:51.72586+00:00
-- url     : https://prove2.me/theorems/3c9075eb-2386-5773-9140-3a5b9103e34c
-- title:
--   A native persistent join computes balanced sequence concatenation in time proportional to the height difference
-- statement:
--   Let two encoded balanced signature trees have heights $h_a,h_b$ and total population fitting a native word. One fixed register program computes the exact ordered measured-tree join, preserving both inputs and every previously allocated record. Writing $f=|h_a-h_b|$, the program uses at most $54f+29$ bounded command steps and allocates at most $28f+13$ words. It returns a valid balanced root and leaves the input and output tapes untouched.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path copying for dynamic signature dictionaries and sequence updates.

import Definitions.hex_c4.hex_d6.Def_DynApproxIdx_Main_NativeBalancedSpineJoin

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureArena

theorem native_balanced_signature_join : NativePersistentJoinSpec := by sorry
end DynApproxIdx.Main
