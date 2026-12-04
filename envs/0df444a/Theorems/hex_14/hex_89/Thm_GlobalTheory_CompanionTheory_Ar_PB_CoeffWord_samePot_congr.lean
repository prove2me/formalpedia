-- Prove2me | Theorems.hex_14.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_samePot_congr
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.samePot_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:32:27.968201+00:00
-- url     : https://prove2.me/theorems/1489d3de-6844-5094-880c-a2299bce2ea9
-- title:
--   Coeff Word: same Pot congr
-- statement:
--   The Coeff Word construction uses the same Pot congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L166-L176

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.samePot_congr {P J : Ideal (MRing ι)} {D : ℕ} (R : AnLogRes P J D) {Y : Type} [TopologicalSpace Y]
    {π : R.X → Y} (hπ : Continuous π) {A : HermLine ι} {Q W : LocPot Y}
    (hA : SamePot R.A Set.univ (potOf R A) (Q.pullback π hπ)) (hW : ∀ x y, W.φ x y = Q.φ x y) :
    SamePot R.A Set.univ (potOf R A) (W.pullback π hπ) := by sorry
