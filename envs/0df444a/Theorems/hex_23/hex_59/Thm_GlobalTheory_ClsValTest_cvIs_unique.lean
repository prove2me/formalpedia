-- Prove2me | Theorems.hex_23.hex_59.Thm_GlobalTheory_ClsValTest_cvIs_unique
-- name    : GlobalTheory.ClsValTest.cvIs_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:38.298321+00:00
-- url     : https://prove2.me/theorems/2359ddd9-49a0-5514-a7e4-34bea50842d0
-- title:
--   Cls Val Test: cv Is unique
-- statement:
--   The Cls Val Test construction uses the cv Is unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/NotLatsOKEven.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/NotLatsOKEven.lean#L120-L125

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

theorem GlobalTheory.ClsValTest.cvIs_unique (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ] {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
    {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {L : Lt E r} {cv cv' : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ}
    (h : CvIs d X bas idx e L cv) (h' : CvIs d X bas idx e L cv') {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    {y₂ : FrPt d.Xo₂ d.c₂ ℂ} (A : AnFib X bas idx e x L y₂) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)}
    (hm : IsMark d.l₂ L mk) (hA : A.Marked mk) : cv mk = cv' mk := by sorry
