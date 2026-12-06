-- Prove2me | Theorems.hex_1d.hex_cb.Thm_GlobalTheory_T_majorant_eq_of_firstColumns_change
-- name    : GlobalTheory.T.majorant_eq_of_firstColumns_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:37:46.931366+00:00
-- url     : https://prove2.me/theorems/1dcbae21-1d57-52b2-8d77-ea64702e938f
-- title:
--   T: majorant eq of first Columns change
-- statement:
--   The T construction uses the majorant eq of first Columns change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantEqOfFirstColumnsChangeStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantEqOfFirstColumnsChangeStatement.lean#L7-L12

import Mathlib
import Definitions.hex_c2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantEqOfFirstColumnsChange
import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantEqOfFirstColumnsChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.majorant_eq_of_firstColumns_change : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x' y : Frame X.Ψ r)
    (τ : X.Ψ) (C : Matrix (Fin X.p0) (Fin X.p0) ℂ), C.det ≠ 0 → (X.gramPos y τ).det ≠ 0 →
    (∀ a : Fin X.p0, col (mat x' τ) (Fin.castLE X.p0_le a) =
      ∑ c : Fin X.p0, C c a • col (mat y τ) (Fin.castLE X.p0_le c)) →
    ∀ v : Fin r → ℂ, X.maj x' τ v = X.maj y τ v := by sorry
