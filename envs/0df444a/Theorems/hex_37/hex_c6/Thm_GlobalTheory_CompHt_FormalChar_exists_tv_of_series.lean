-- Prove2me | Theorems.hex_37.hex_c6.Thm_GlobalTheory_CompHt_FormalChar_exists_tv_of_series
-- name    : GlobalTheory.CompHt.FormalChar.exists_tv_of_series
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:47.25327+00:00
-- url     : https://prove2.me/theorems/37c6b508-5e75-5925-8662-dafd6246ce34
-- title:
--   Formal Char: exists tv of series
-- statement:
--   The Formal Char construction uses the exists tv of series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L396-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L396-L432

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C] {V : Type} [CommRing V] [IsLocalRing V] [Algebra V O]
  {G : Over (Sp V)} [GrpObj G] {π : P.G.left ⟶ G.left} (hπ : IsGrpPullback P.G G (spMap (algebraMap V O)) π)
  {d : ℕ} {x : JetSer.Fam G (Fin d)} (hx : Chart.IsUnivChart G d x) (L : FGLaw V d) (hL : JetSer.IsLawOf x L.F)
include hπ hx hL

theorem GlobalTheory.CompHt.FormalChar.exists_tv_of_series {u : PS O 1 d} (hu : IsCh (L.mapF (algebraMap V O)) u) :
    ∃ χ : Tv P.Gt p, ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra O R], (p : R) ^ n = 0 →
      ∀ w : specO O (DualNumber R) ⟶ torsion P.Gt (p ^ n),
        ptMap (TrivSqZeroExt.fstHom O R R) ≫ w ≫ torsion.ι P.Gt (p ^ n) = 1 →
        ∀ k, (∃ h, HasVal x u ((P.cmp _ h (w ≫ torsion.ι P.Gt (p ^ n))).left ≫ π) k) →
          (unitOf (w ≫ χ.χ n) : DualNumber R) = k := by sorry
