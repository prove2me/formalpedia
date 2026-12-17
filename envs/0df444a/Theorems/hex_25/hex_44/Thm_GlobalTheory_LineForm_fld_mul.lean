-- Prove2me | Theorems.hex_25.hex_44.Thm_GlobalTheory_LineForm_fld_mul
-- name    : GlobalTheory.LineForm.fld_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:10.222363+00:00
-- url     : https://prove2.me/theorems/25445e51-e536-58a8-be5a-9a2b18b8561b
-- title:
--   Line Form: fld mul
-- statement:
--   The Line Form construction uses the fld mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineCurvature.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineCurvature.lean#L48-L49

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.LineForm.fld_mul (f g : A.Pt → Ev n) : fld A (f * g) = fld A f * fld A g := by sorry
