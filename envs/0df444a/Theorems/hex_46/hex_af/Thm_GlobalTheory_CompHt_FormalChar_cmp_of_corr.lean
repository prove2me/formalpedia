-- Prove2me | Theorems.hex_46.hex_af.Thm_GlobalTheory_CompHt_FormalChar_cmp_of_corr
-- name    : GlobalTheory.CompHt.FormalChar.cmp_of_corr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:32.620574+00:00
-- url     : https://prove2.me/theorems/46af1c39-6819-5e82-9c18-610afd069233
-- title:
--   Formal Char: cmp of corr
-- statement:
--   The Formal Char construction uses the cmp of corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L335-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L335-L345

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
open GlobalTheory.HTLat.OmegaRank GlobalTheory.ChartBaseChange GlobalTheory.SeriesValue GlobalTheory.HodgeTateImage
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FGLaw)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl)
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)

theorem GlobalTheory.CompHt.FormalChar.cmp_of_corr {R R' : Type} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R']
    {x : specO O R ⟶ P.Gt} {y : specO O R ⟶ P.G} (h : Corr P x y) (θ : R →ₐ[O] R') (hR : IsNilpotent (p : R')) :
    P.cmp R' hR (ptMap θ ≫ x) = ptMap θ ≫ y := by sorry
