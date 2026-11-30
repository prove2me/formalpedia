-- Prove2me | Theorems.hex_0b.hex_24.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_first_weight_bounds
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pair_first_weight_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:16:08.508635+00:00
-- url     : https://prove2.me/theorems/0b243315-5fca-4b7f-9f29-ca464ce918bb
-- title:
--   Pf: pair first weight bounds
-- statement:
--   The Pf construction uses the pair first weight bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L226-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L226-L236

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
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
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.pair_first_weight_bounds (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) [NeZero r] :
    0 ≤ lam ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ ∧ lam ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ ≤ pairC mu s := by sorry
