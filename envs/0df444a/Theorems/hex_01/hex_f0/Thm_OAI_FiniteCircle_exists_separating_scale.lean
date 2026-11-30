-- Prove2me | Theorems.hex_01.hex_f0.Thm_OAI_FiniteCircle_exists_separating_scale
-- name    : OAI.FiniteCircle.exists_separating_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T14:24:59.72857+00:00
-- url     : https://prove2.me/theorems/01f0ab91-b40e-45d5-a554-754daff68203
-- title:
--   Every $1\le q\le m$ admits a dyadic scale $2^k\le m$ with $q\le4\cdot2^k$ and $2\cdot2^k\le q+1$
-- statement:
--   **Theorem.** Let $m$ and $q$ be natural numbers with $0<q\le m$. Then there is an integer $k$ with $0\le k\le\lfloor\log_2m\rfloor$ such that
--
--   $$
--   1\le2^{k}\le m,\qquad q\le4\cdot2^{k},\qquad 2\cdot2^{k}\le q+1 .
--   $$
--
--   In other words, among the dyadic scales $s=2^{k}\le m$ there is one with $q/4\le s\le(q+1)/2$. In the recursive histogram embedding of edit distance, windows are taken at all dyadic scales $s=2^{k}$ with $k\le\lfloor\log_2m\rfloor$. When two blocks of length $m$ have deficit $q$, this lemma selects a scale that is small enough ($2s\le q+1$) for every pair of windows of length $m-s+1$ cut from the two blocks to still have deficit at least $s$, and large enough ($q\le4s$) for the resulting lower bound $s$ on the expected histogram distance to recover a quarter of the deficit.
--
--   **Formalization Note** The scale index $k$ is an element of `Fin (Nat.log 2 m + 1)`, where `Nat.log 2 m` is $\lfloor\log_2m\rfloor$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/FiniteCircle/Separation.lean#L81-L101

import Mathlib
import Definitions.hex_c0.hex_a4.Def_FiniteCircle
import Definitions.hex_ae.hex_e6.Def_OAI_Combinatorics_FiniteCircle_Model
import Definitions.hex_ce.hex_52.Def_OAI_Combinatorics_FiniteCircle_Edit
import Definitions.hex_ba.hex_f7.Def_OAI_Combinatorics_FiniteCircle_Matching
import Definitions.hex_5c.hex_96.Def_OAI_Combinatorics_FiniteCircle_TaggedRows
import Definitions.hex_bf.hex_f6.Def_OAI_Combinatorics_FiniteCircle_PhaseCost
import Definitions.hex_ca.hex_67.Def_OAI_Combinatorics_FiniteCircle_CircleWords
import Definitions.hex_7f.hex_5b.Def_OAI_Combinatorics_FiniteCircle_MaskSeparation
import Definitions.hex_f0.hex_19.Def_OAI_Combinatorics_FiniteCircle_ExcludedSeparation
import Definitions.hex_b2.hex_c8.Def_OAI_Combinatorics_FiniteCircle_MaskDescent
import Definitions.hex_46.hex_6e.Def_OAI_Combinatorics_FiniteCircle_ExcludedDescent
import Definitions.hex_ea.hex_65.Def_OAI_Combinatorics_FiniteCircle_Primes
import Definitions.hex_59.hex_35.Def_OAI_Combinatorics_FiniteCircle_Fourier
import Definitions.hex_ea.hex_c7.Def_OAI_Combinatorics_FiniteCircle_DyadicShifts
import Definitions.hex_71.hex_e6.Def_OAI_Combinatorics_FiniteCircle_MaskBranching
import Definitions.hex_fb.hex_b7.Def_OAI_Combinatorics_FiniteCircle_TreeBranching
import Definitions.hex_75.hex_a7.Def_OAI_Combinatorics_FiniteCircle_Translations
import Definitions.hex_7b.hex_d8.Def_OAI_Combinatorics_FiniteCircle_Distortion
import Definitions.hex_93.hex_d5.Def_OAI_Combinatorics_FiniteCircle_BlockMatching
import Definitions.hex_f2.hex_1d.Def_OAI_Combinatorics_FiniteCircle_OffsetRecovery
import Definitions.hex_e3.hex_8d.Def_OAI_Combinatorics_FiniteCircle_RandomCodes
import Definitions.hex_f0.hex_32.Def_OAI_Combinatorics_FiniteCircle_Codes
import Definitions.hex_21.hex_df.Def_OAI_Combinatorics_FiniteCircle_Lower
import Definitions.hex_57.hex_0c.Def_OAI_Combinatorics_FiniteCircle_Windows
import Definitions.hex_2a.hex_6a.Def_OAI_Combinatorics_FiniteCircle_Partitions
import Definitions.hex_6b.hex_14.Def_OAI_Combinatorics_FiniteCircle_Histograms
import Definitions.hex_df.hex_3e.Def_OAI_Combinatorics_FiniteCircle_Separation

open OAI OAI.FiniteCircle
open scoped BigOperators List
open scoped ComplexConjugate
open RCLike Module
open Classical

theorem OAI.FiniteCircle.exists_separating_scale {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) :
    ∃ k : Fin (Nat.log 2 m + 1), 1 ≤ 2^k.val ∧ 2^k.val ≤ m ∧
      q ≤ 4 * 2^k.val ∧ 2 * 2^k.val ≤ q+1 := by sorry
