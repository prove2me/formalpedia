-- Prove2me | Theorems.hex_41.hex_0e.Thm_P2M_ChowFormHeightComparison__CF_C_resG_algX_7f5d5a9da660
-- name    : P2M_ChowFormHeightComparison__CF_C_resG_algX_7f5d5a9da660
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:04.280777+00:00
-- url     : https://prove2.me/theorems/410e275b-49a3-53c1-94a9-7443a03c8cd2
-- title:
--   P2 M Chow Form Height Comparison  CF C res G alg X 7f5d5a9da660: P2 M Chow Form Height Comparison  CF C res G alg X 7f5d5a9da660
-- statement:
--   The P2 M Chow Form Height Comparison  CF C res G alg X 7f5d5a9da660 construction uses the P2 M Chow Form Height Comparison  CF C res G alg X 7f5d5a9da660 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L55-L57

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

theorem P2M_ChowFormHeightComparison__CF_C_resG_algX_7f5d5a9da660 {U W : Z.Opens} (h : W ≤ U) (a : R) : resG Z h (algX p U a) = algX p W a := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«resG_algX» := P2M_ChowFormHeightComparison__CF_C_resG_algX_7f5d5a9da660
