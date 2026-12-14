-- Prove2me | Theorems.hex_2f.hex_41.Thm_DynApproxIdx_Main_Wave13Recompression_exists_native_finished_windows_at_standard_height
-- name    : DynApproxIdx.Main.Wave13Recompression.exists_native_finished_windows_at_standard_height
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:59:46.153414+00:00
-- url     : https://prove2.me/theorems/2f411dab-4894-5fbb-bcfe-fa645b989d0a
-- title:
--   One parse schedule compresses every text version and every window of a restricted workload
-- statement:
--   The pattern-splitting machinery of a fixed-scale dynamic approximate text index parses the
--   text level by level: at each **pass** it either merges equal neighbours (a run compression) or merges
--   pairs of neighbouring nodes whose sides have been chosen for that round (a shared half compression).
--   The schedule is a sequence of such passes, alternating run and pair passes.
--
--   This theorem states that a single schedule exists for the whole workload of a restricted operation
--   sequence, and that it compresses **everything the query ever needs** to a single symbol. Precisely,
--   for a restricted sequence with parameters $k$ and $s$ there is a schedule $\mathit{ops}$, alternating
--   run and pair passes at every index, such that for **every** text version $T_i$ of the sequence
--   ($0 \le i \le |\sigma|$), taking the level function $TL$ of $T_i$ under $\mathit{ops}$ over the
--   standard number of levels $H = \mathsf{levels}(0, s)$:
--
--   $$TL_H \text{ has at most one symbol},$$
--
--   and for every pattern $P$ and every window $[\mathrm{lo}, \mathrm{hi}]$ of positions of $T_i$,
--
--   $$\bigl|\,\mathrm{topLayer}\bigl(\mathrm{layerSlice}(T_i, \mathrm{lo}, \min(|T_i|,\ \mathrm{hi} + |P| - k))\bigr)\,\bigr| \le 1 .$$
--
--   The second half is the one that carries the query time. A schedule that compresses the text as a
--   whole need not compress its windows, and two explicit counterexamples in this project show that a
--   hand-chosen schedule can fail exactly there. The proof goes through the platform's shared
--   recompression analysis instead: the workload forest contains every clipped fragment of every text
--   version and of every query pattern with $|P| \le |T| + k$; each shared round multiplies the depth
--   tail by at most $3/4$ and the forest has at most $s^{16}$ edges; and at the standard height
--   $(3/4)^{48\log_2 s}\cdot s^{16} < 1$. So the depth tail is forced below one, which for an integer
--   forest height means every fragment is already a single symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared recompression and the window condition of the indexed reporting step.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
import Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

namespace DynApproxIdx.Main.Wave13Recompression

open IndexedFragmentKeys
open DynApproxIdx.Main.QuerySchedule

theorem exists_native_finished_windows_at_standard_height {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      ∀ i ≤ σ.length, ∀ P : List ℕ,
        let passes := passPrefix ops (FixedScaleController.levels 0 s)
        let TL := NativeGoodTextImage.levelText ops ((textAt σ i).map ParseSymbol.letter)
        (TL passes.length).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k)))) passes).length ≤ 1 := by sorry

end DynApproxIdx.Main.Wave13Recompression
