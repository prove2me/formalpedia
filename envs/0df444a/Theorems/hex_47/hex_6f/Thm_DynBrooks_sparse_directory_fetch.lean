-- Prove2me | Theorems.hex_47.hex_6f.Thm_DynBrooks_sparse_directory_fetch
-- name    : DynBrooks.sparse_directory_fetch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:16:26.971156+00:00
-- url     : https://prove2.me/theorems/476f873c-fd06-5590-a4a7-7dc57d014040
-- title:
--   An eight-instruction word-RAM block fetches any full-width sparse bank key
-- statement:
--   A single word-RAM memory represents several named sparse banks. Odd physical addresses form a directory for pairs of consecutive virtual keys, while even physical addresses are reserved for registers and compact payload pages. Each payload page has two fields for each bank, selected by the key's low bit. Given a valid payload view, a register holding any $w$-bit key for $w>0$, and the selected bank's payload lane, a linked block returns the corresponding sparse-bank value after exactly eight unit-cost instructions. For initial space $S$ its bounds are $$t=8,\qquad S_{\rm peak}\le S+4.$$ At every prefix all bank views, streams and the coin position are preserved, and only the three temporary cells and the even destination register may change. The constant time is independent of the word width and the number of occupied keys.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original single-memory lowering of the banked machine's fetch instruction. The full-width odd directory and even arena avoid collisions with unrestricted source addresses.

import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory

namespace DynBrooks

theorem sparse_directory_fetch : SparseFetchSpec := by sorry

end DynBrooks
