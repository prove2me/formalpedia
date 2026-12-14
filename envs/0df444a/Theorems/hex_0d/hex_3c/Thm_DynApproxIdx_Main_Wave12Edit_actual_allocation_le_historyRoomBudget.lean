-- Prove2me | Theorems.hex_0d.hex_3c.Thm_DynApproxIdx_Main_Wave12Edit_actual_allocation_le_historyRoomBudget
-- name    : DynApproxIdx.Main.Wave12Edit.actual_allocation_le_historyRoomBudget
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T02:24:34.126641+00:00
-- url     : https://prove2.me/theorems/0d3cccc4-7ce2-5b30-a1cc-fd860ff4aa34
-- title:
--   One edit's arena allocation fits the split room budget, uniformly in the splice position
-- statement:
--   **Statement.** Let a live split ledger describe the raw name table of the fixed-scale machine: `t` is the interned table, `L` the parse vocabulary, `T` the current text, `old` the previous table, `B` the radix, and `top` the raw cursor, all in a state carrying the ledger. Suppose the vocabulary is bounded by the history length, $|L| \le N$, and that the edit $e$ keeps the text inside the window, $|T| + \mathrm{newLength}(e) < M$. Then the arena cost of performing $e$ at *any* splice position $i$ — the size of the newly interned table, plus the words of the replacement, plus the words of the tree splice — is at most
--
--   $$\mathrm{historyRoomBudget}(M,N) = 1100\cdot \mathrm{spliceBound}(M)^2 + 8M + 64 + 1120\cdot \mathrm{historyNameBound}(N)^2 .$$
--
--   The conclusion has two parts: the scale-squared splice charge together with the interned and replaced words, and, uniformly in the position identifier, the exact word count `spliceWords` of the native sequence splice.
--
--   **Role.** This is the accounting step that lets the room parameter of the split ledger be a fixed function of $(M,N)$ rather than a per-run assumption. The two terms are not interchangeable: the splice term is the platform's own allowance for a sequence splice, and the interning term grows like the square of the logarithm of the history length, because deleted letters stay interned — a bound on the current text alone cannot pay for them.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the space accounting of the fixed-scale image. Definition DynApproxIdx_Main_HistoryRoomBudget (41e15115-b212-50d5-805a-06f65d281859).

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_41.hex_e1.Def_DynApproxIdx_Main_HistoryRoomBudget
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit
import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open NativeFallbackImage (spliceBound)
open NativeLetterIngress (Edit allocated)
open NativeRawBaseEditMeaning (replacement)

namespace Wave12Edit

theorem actual_allocation_le_historyRoomBudget {M N R U inv B top i : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hnames : L.length ≤ N)
    (hfit : T.length + e.newLength < M) :
    allocated t e + NativeRawBaseReplacement.used e +
        1100 * (NativeRunRejectedEdit.spliceScale T.length e.newLength) ^ 2 ≤
      historyRoomBudget M N ∧
    ∀ id : ℕ, allocated t e + NativeRawBaseReplacement.used e +
        spliceWords old (replacement e id) i e.oldLength ≤ historyRoomBudget M N := by
  sorry

end Wave12Edit

end DynApproxIdx.Main
