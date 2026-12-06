-- Prove2me | Theorems.hex_38.hex_ed.Thm_GlobalTheory_T_exists_dominant_weight_shift_flatLineDet
-- name    : GlobalTheory.T.exists_dominant_weight_shift_flatLineDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:22.53203+00:00
-- url     : https://prove2.me/theorems/38ed2182-6526-5f91-9f4a-93adb20c69d7
-- title:
--   T: exists dominant weight shift flat Line Det
-- statement:
--   The T construction uses the exists dominant weight shift flat Line Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDominantWeightShiftFlatLineDetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDominantWeightShiftFlatLineDetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantWeightShiftFlatLineDet
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_08.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantWeightShiftFlatLineDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dominant_weight_shift_flatLineDet : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (τ : Psi H), Dom a n → (∀ ρ i, i < Dw.mult ρ → 2 ≤ a (ρ, i)) → ∃ a' : (E →+* ℂ) × ℕ → ℕ, Dom a' n ∧ (∀ ρ i, i < Dw.mult ρ → 1 ≤ a' (ρ, i)) ∧ exZ Dw (wtZ a' n) = exZ Dw (wtZ a n + wtOf Dw (flatWt Dw τ) 0) := by sorry
