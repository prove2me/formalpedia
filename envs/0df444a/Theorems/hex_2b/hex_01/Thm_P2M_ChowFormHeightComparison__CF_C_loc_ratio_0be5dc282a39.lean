-- Prove2me | Theorems.hex_2b.hex_01.Thm_P2M_ChowFormHeightComparison__CF_C_loc_ratio_0be5dc282a39
-- name    : P2M_ChowFormHeightComparison__CF_C_loc_ratio_0be5dc282a39
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:15:44.340787+00:00
-- url     : https://prove2.me/theorems/2b01e0b9-2586-5a42-814b-b6a03453df81
-- title:
--   P2 M Chow Form Height Comparison  CF C loc ratio 0be5dc282a39: P2 M Chow Form Height Comparison  CF C loc ratio 0be5dc282a39
-- statement:
--   The P2 M Chow Form Height Comparison  CF C loc ratio 0be5dc282a39 construction uses the P2 M Chow Form Height Comparison  CF C loc ratio 0be5dc282a39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L95-L105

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

theorem P2M_ChowFormHeightComparison__CF_C_loc_ratio_0be5dc282a39 {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
    (ht : ∀ j i, resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s j).f i) =
      resG Z (inf_le_left : nonzeroLocus (s k) ⊓ B.U i ≤ nonzeroLocus (s k)) (t j) *
        resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s k).f i))
    (hk : y ∈ ptsIn p σ (nonzeroLocus (s k))) (hi : y ∈ ptsIn p σ (B.U i)) (l : Fin m) :
    loc p s σ i y l = ev p σ _ (t l) y * loc p s σ i y k := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«loc_ratio» := P2M_ChowFormHeightComparison__CF_C_loc_ratio_0be5dc282a39
