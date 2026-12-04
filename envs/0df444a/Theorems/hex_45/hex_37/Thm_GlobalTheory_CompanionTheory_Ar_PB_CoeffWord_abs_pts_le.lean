-- Prove2me | Theorems.hex_45.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_pts_le
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_pts_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:23:08.322936+00:00
-- url     : https://prove2.me/theorems/4537b0f5-5767-5684-ab8b-2bad66673f86
-- title:
--   Coeff Word: abs pts le
-- statement:
--   The Coeff Word construction uses the abs pts le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L248-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L248-L286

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
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06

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
variable {D : ℕ} {σ : Type}

theorem GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_pts_le (hE : ResExistsStatement) {S : AnSys D σ} [Fintype σ] {P : Ideal (MRing ι)}
    (Re Re' : Realis S P) {thH : LocPot S.X} (hth : IsPotential S.A thH) {T : Finset ℕ} {α : ℕ → ℝ}
    {H : HermLine ι} (hHs : IsSmoothHerm H)
    (hHp : SamePot Re.R.A Set.univ (potOf Re.R H) (thH.pullback Re.π Re.holo.1))
    (hV : ∀ a t, 0 < t → t ≤ S.t₀ → VertClose P T α (Re.line a t) (Re'.line a t))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ S.t₀) (L : Fin D → HermLine ι)
    (hL : ∀ i, L i = H ∨ ∃ a, L i = (Re.line a t).tensor H ∨ L i = (Re'.line a t).tensor H) :
    |ptsIntegral P (pot L) fun _ => 1| ≤ Re.deg * wordBound S thH := by sorry
