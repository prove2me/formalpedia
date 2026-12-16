-- Prove2me | Theorems.hex_43.hex_90.Thm_DynApproxIdx_Main_replay_array_correct
-- name    : DynApproxIdx.Main.replay_array_correct
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-15T23:15:51.707796+00:00
-- url     : https://prove2.me/theorems/4390d128-8121-5090-aa14-90a01be94631
-- title:
--   Replaying a chronological edit log reconstructs the text and preserves the surrounding memory
-- statement:
--   Let $s$ be a scale and let $E$ be a list of at most $4s$ valid insertions and deletions taking the empty text to $T$. Let $R>200+24s$ be the bound on numerical operands, and assume each inserted symbol is below $R$. The count in cell $141$ and the three-word records starting at $200+8s$ encode $E$ in chronological order. Cell $129$ holds $s$.
--
--   The fixed replay program admits a bounded-operand evaluation from every such configuration. It terminates with $|T|$ in cell $131$ and the characters of $T$ in order starting at address $160$. It preserves the input, output, query parameters, the edit log, and every heap cell outside the length field and the reserved array $[160,161+4s)$. The program also meets the compiler's register requirement. The existence of a finite evaluation here suffices because the caller uses this reconstruction on exceptional tapes.
-- source:
--   Auxiliary construction for DynApproxIdx.Main.small_threshold_window_handlers (https://prove2.me/theorems/b610f849-d264-5360-9451-ee1d9177a4e3) in the Dynamic Approximate Text Indexing mission. Uses the mission's FlatIndex and NativeRawSearch formalizations. The use of a chronological edit log and scratch reconstruction on an exceptional tape is a separate implementation choice for this proof.

import Definitions.hex_ca.hex_42.Def_DynApproxIdx_Main_ReplayArray

namespace DynApproxIdx.Main

theorem replay_array_correct : ReplayArray.ReplaySpec := by sorry

end DynApproxIdx.Main
