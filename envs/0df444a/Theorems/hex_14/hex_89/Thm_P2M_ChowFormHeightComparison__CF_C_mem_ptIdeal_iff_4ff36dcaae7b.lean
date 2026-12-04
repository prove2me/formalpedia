-- Prove2me | Theorems.hex_14.hex_89.Thm_P2M_ChowFormHeightComparison__CF_C_mem_ptIdeal_iff_4ff36dcaae7b
-- name    : P2M_ChowFormHeightComparison__CF_C_mem_ptIdeal_iff_4ff36dcaae7b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:15:52.045522+00:00
-- url     : https://prove2.me/theorems/148990c9-7134-506c-bb39-4c53354f6781
-- title:
--   P2 M Chow Form Height Comparison  CF C mem pt Ideal iff 4ff36dcaae7b: P2 M Chow Form Height Comparison  CF C mem pt Ideal iff 4ff36dcaae7b
-- statement:
--   The P2 M Chow Form Height Comparison  CF C mem pt Ideal iff 4ff36dcaae7b construction uses the P2 M Chow Form Height Comparison  CF C mem pt Ideal iff 4ff36dcaae7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L163-L165

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m : ℕ}
variable {Z : Scheme.{0}} {B : LB Z} {p : Z ⟶ Sp R} {s : Fin m → B.Sec} {σ : R →+* ℂ}
variable {y y' : CxPts p σ} {i j : B.ι}
variable [IsIntegral Z]

theorem P2M_ChowFormHeightComparison__CF_C_mem_ptIdeal_iff_4ff36dcaae7b {z : Z} {q : MvPolynomial (Fin m) R} :
    q ∈ ptIdeal p s z ↔ ∀ i (h : z ∈ B.U i), coneHom p s z i h q = 0 := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«mem_ptIdeal_iff» := P2M_ChowFormHeightComparison__CF_C_mem_ptIdeal_iff_4ff36dcaae7b
