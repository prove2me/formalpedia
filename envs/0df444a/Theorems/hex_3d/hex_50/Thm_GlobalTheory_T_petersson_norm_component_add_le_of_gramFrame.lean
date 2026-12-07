-- Prove2me | Theorems.hex_3d.hex_50.Thm_GlobalTheory_T_petersson_norm_component_add_le_of_gramFrame
-- name    : GlobalTheory.T.petersson_norm_component_add_le_of_gramFrame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:08:24.171278+00:00
-- url     : https://prove2.me/theorems/3d507d6a-5334-50ad-a5fc-130b4a33f8df
-- title:
--   T: petersson norm component add le of gram Frame
-- statement:
--   The T construction uses the petersson norm component add le of gram Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrameStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrameStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrame
import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.petersson_norm_component_add_le_of_gramFrame : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) {D : D7} (V : (c.F →+* ℂ) → HSp D) (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r) (Z : Comp Xo c) (G : WTZ E), GoodOn U x V dict Z G → ∀ σ (f g : cuspOn U Z G), normOn U x V dict Z G σ (f + g) ≤ normOn U x V dict Z G σ f + normOn U x V dict Z G σ g := by sorry
