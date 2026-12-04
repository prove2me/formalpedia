-- Prove2me | Theorems.hex_28.hex_77.Thm_GlobalTheory_ClsValTest_exists_datEq
-- name    : GlobalTheory.ClsValTest.exists_datEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:05.415557+00:00
-- url     : https://prove2.me/theorems/28779b15-bf42-557e-9924-c4f191a09c27
-- title:
--   Cls Val Test: exists dat Eq
-- statement:
--   The Cls Val Test construction uses the exists dat Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/NotLatsOKEven.lean#L81-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/NotLatsOKEven.lean#L81-L118

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_StandardLatticeGoodPlace
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotLatsOKEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsValTest
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ClsValTest.exists_datEq (d : DeltaDat Xo c n) (hI : d.l₂.Mb ≤ d.I) (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ)
    (x₀ : Fin n → LaI Xo c d) (hx : Submodule.span (𝓞 E) (Set.range x₀) = ⊤) :
    ∃ w : (Fin n → LevQ Dw d.l₂) → c.F, DatEq d ψ w ∧
      ∀ (k : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) (a : Fin n → Dw.La),
        (∀ b, (Submodule.Quotient.mk (a b) : LaI Xo c d) = k (x₀ b)) →
        w (fun b => Submodule.Quotient.mk (a b)) = (ψ k : c.Fˣ) := by sorry
