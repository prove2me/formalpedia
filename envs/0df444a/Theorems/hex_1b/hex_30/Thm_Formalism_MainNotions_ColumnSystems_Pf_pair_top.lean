-- Prove2me | Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pair_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:25:35.674139+00:00
-- url     : https://prove2.me/theorems/1b302d05-8e8c-5d83-94e3-17f248eb3270
-- title:
--   Pf: pair top
-- statement:
--   The Pf construction uses the pair top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L104-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L104-L157

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.pair_top {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ}
    (h : IsChain (kLetters A Ai Ci) mu) (i : Fin s) :
    Strip (fun t : Fin r => mu ⟨2 * i.val + 2, by omega⟩ t.succ) (fun t : Fin r => mu ⟨2 * i.val + 1, by omega⟩ t.succ)
        (pairW mu i.val).toNat ∧
      Strip (fun t : Fin r => mu ⟨2 * i.val + 2, by omega⟩ t.succ) (fun t : Fin r => mu ⟨2 * i.val + 3, by omega⟩ t.succ)
        (Ci i - (pairSg mu Ai i).toNat) ∧
      0 ≤ pairW mu i.val ∧ pairW mu i.val ≤ Ai i ∧ 0 ≤ pairSg mu Ai i ∧ pairSg mu Ai i ≤ Ci i ∧
      (∀ t : Fin r, t.val = 0 → mu ⟨2 * i.val + 2, by omega⟩ t.succ ≤ pairC mu i.val) ∧
      (∀ t : Fin r, t.val = 0 → mu ⟨2 * i.val + 2, by omega⟩ t.succ ≤ pairC mu (i.val + 1)) := by sorry
