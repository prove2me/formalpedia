-- Prove2me | Theorems.hex_0c.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_component
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:05:13.152567+00:00
-- url     : https://prove2.me/theorems/0cda2f17-0f9e-4cae-8c44-f1ff25a65cee
-- title:
--   Riemann Tau: component
-- statement:
--   The Riemann Tau construction uses the component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PeriodHermitianTypeCompatibility.lean#L200-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PeriodHermitianTypeCompatibility.lean#L200-L241

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.component (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ))
    (hlin : ∀ (a : 𝓞 E) x i, P (a • x) i = ty i (a : E) * P x i) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hEF : ∀ x y, (hermForm Hm (P x) (P y)).im = D.EF x y)
    (hb : ∀ j k, ty j ≠ ty k → Hm j k = 0) (τ : E →+* ℂ) (x y : D.La) :
    hermForm Hm (tyPart ty τ (P x)) (tyPart ty τ (P y)) -
        star (hermForm Hm (tyPart ty (ComplexEmbedding.conjugate τ) (P x))
          (tyPart ty (ComplexEmbedding.conjugate τ) (P y))) =
      2 * Complex.I * τ (sesq D x y) := by sorry
