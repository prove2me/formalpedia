-- Prove2me | Theorems.hex_00.hex_6e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_tau_count
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.tau_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:35.71426+00:00
-- url     : https://prove2.me/theorems/006ee0fb-2d09-5af6-b9aa-0bc0e9f15b5b
-- title:
--   T: tau count
-- statement:
--   The T construction uses the tau count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DomOfStripDown.lean#L45-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DomOfStripDown.lean#L45-L198

import Definitions.hex_3f.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TailTGlueT
import Definitions.hex_07.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DomOfStripDown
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
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}
open Classical

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.tau_count (D : Formalism.BasicNotions.D7) (h3 : admB3 D) (h4 : ColumnFamilyLowerSet D) (H : HypT N n0 r K LL B od bb a La p)
    (hfin : (SAll (r := r) (K := K) LL n0 B).Finite) :
    ∀ (t s : ℕ) (hst : s + t = N) (_ht : t ≤ r) (μ0 : Fin (N + 1) → Fin (r + K) → ℤ), VP LL n0 B s μ0 →
      (Af hfin s μ0).card = stCount (K + t) (tailT t (μ0 ⟨s, by omega⟩)) := by sorry
