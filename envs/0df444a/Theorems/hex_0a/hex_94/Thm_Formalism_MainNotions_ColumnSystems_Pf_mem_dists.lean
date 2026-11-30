-- Prove2me | Theorems.hex_0a.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_dists
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mem_dists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:51:22.407861+00:00
-- url     : https://prove2.me/theorems/0a943572-5c0b-4dff-8a57-239df671e728
-- title:
--   Pf: mem dists
-- statement:
--   The Pf construction uses the mem dists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L85-L88

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.mem_dists {TT : Finset (Fin n')} {j : Fin (numSeg TT)} {d : ℕ} :
    d ∈ segDists TT j ↔ ∃ s, (s ∈ TT ∧ ¬ Even s.val ∧ 0 < cdist (segStart TT j) s ∧
      cdist (segStart TT j) s < segG TT j) ∧ cdist (segStart TT j) s = d := by sorry
