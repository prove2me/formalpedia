-- Prove2me | Theorems.hex_41.hex_4b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_nu_last_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.nu_last_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:42:23.339902+00:00
-- url     : https://prove2.me/theorems/414b62c6-8897-561f-8db4-b99ee429bd90
-- title:
--   T: nu last le
-- statement:
--   The T construction uses the nu last le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L113-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L113-L146

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.nu_last_le [NeZero r] {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ}
    {a La : ℝ} {p : ℕ} (H : HypT N n0 r K LL B od bb a La p) {dd : Fin N → ℕ} (P : PPath (r + K) N LL dd)
    (hdd : ∀ i : Fin N, i.val < n0 → dd i = B i) (i : Fin N) (hi : r ≤ i.val) :
    ((plPart P.mu i.castSucc (lastIdx r) : ℤ) : ℝ) ≤ 2 * (B (od i) : ℝ) := by sorry
