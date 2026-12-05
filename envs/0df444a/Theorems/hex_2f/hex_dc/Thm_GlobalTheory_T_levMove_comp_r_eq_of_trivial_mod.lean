-- Prove2me | Theorems.hex_2f.hex_dc.Thm_GlobalTheory_T_levMove_comp_r_eq_of_trivial_mod
-- name    : GlobalTheory.T.levMove_comp_r_eq_of_trivial_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:36:55.485058+00:00
-- url     : https://prove2.me/theorems/2fdcef55-3516-57a0-a029-27d007edeb79
-- title:
--   T: lev Move comp r eq of trivial mod
-- statement:
--   The T construction uses the lev Move comp r eq of trivial mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevMoveCommLevelMapOfTrivialModStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevMoveCommLevelMapOfTrivialModStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevMoveCommLevelMapOfTrivialMod
import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_9c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevMoveCommLevelMapOfTrivialModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levMove_comp_r_eq_of_trivial_mod : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), 1 ≤ Dw.p + Dw.q → d.IsLev → d.l₂.A = 1 → (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) → ∀ (ρ₂ : d.Xo₂.X ⟶ d.Xo₂.X) (ν₂ : SABMap d.Xo₂.univ.t d.Xo₂.univ.t ρ₂) (g gA : Dw.La →ₗ[𝓞 E] Dw.La), IsIso ρ₂ → IsLevMove ρ₂ ν₂ g gA → (∀ a, g a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)) → ρ₂ ≫ d.r = d.r ∧ ν₂.φ ≫ d.m.φ = d.m.φ := by sorry
