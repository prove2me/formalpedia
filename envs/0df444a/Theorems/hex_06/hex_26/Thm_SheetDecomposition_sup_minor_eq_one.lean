-- Prove2me | Theorems.hex_06.hex_26.Thm_SheetDecomposition_sup_minor_eq_one
-- name    : SheetDecomposition.sup_minor_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:20.599432+00:00
-- url     : https://prove2.me/theorems/0626d98e-a48c-5ca9-a29a-c5aa0e6cdc89
-- title:
--   Sheet Decomposition: sup minor eq one
-- statement:
--   The Sheet Decomposition construction uses the sup minor eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L123-L135

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)

theorem SheetDecomposition.sup_minor_eq_one {n r : ℕ} (H : Matrix (Fin n) (Fin r) Ω₃) (G : Matrix (Fin r) (Fin n) Ω₃) (hH : ∀ a l, H a l ∈ O)
    (hG : ∀ l b, G l b ∈ O) (h : H * G = 1) :
    (Finset.univ.sup fun I : Fin n → Fin r => O.valuation (Matrix.of fun a b => G (I a) b).det) = 1 := by sorry
