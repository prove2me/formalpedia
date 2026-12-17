-- Prove2me | Theorems.hex_3d.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_VsReg_Chart_mem_chartQ
-- name    : GlobalTheory.CompanionTheory.Ar.VsReg.Chart.mem_chartQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:16.226485+00:00
-- url     : https://prove2.me/theorems/3d51f263-41b9-55c7-a07b-d37f66086c8e
-- title:
--   Chart: mem chart Q
-- statement:
--   The Chart construction uses the mem chart Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscComponentGrowth.lean#L166-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscComponentGrowth.lean#L166-L255

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
import Definitions.hex_1e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscComponentGrowth
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.VsReg GlobalTheory.CompanionTheory.Ar.VsReg.Chart
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.Targets
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [Algebra ℚ Ω]

theorem GlobalTheory.CompanionTheory.Ar.VsReg.Chart.mem_chartQ (hD : DiscFor Ω) {y : (Σ k, ι k) → Ω} {a : K → ℤ} {s : Ω}
    {Hb : ((Σ k, ι k) → ℂ) → ℝ} {w f₀ : MRing ι} (hBir : Birational y) (hSm : SmoothGenericFibreM y)
    (hw : Small.IsFormOff (mCoordIdeal y) w) (hf : Small.IsFormOff (mCoordIdeal y) f₀)
    (hVal : ∀ z ∈ mcPts (mCoordIdeal y), MvPolynomial.aeval z w ≠ 0 → Small.ValLe y a s z (Hb z))
    (hGrow : ∀ Zf : ℂ → (Σ k, ι k) → ℂ, (∀ p, DifferentiableOn ℂ (fun z => Zf z p) (Metric.ball 0 1)) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Zf z ∈ mcPts (mCoordIdeal y)) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → MvPolynomial.aeval (Zf z) f₀ ≠ 0) →
      ∃ (C ρ : ℝ) (M : ℕ), 0 < ρ ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → Hb (Zf z) ≤ C * (1 + |Real.log ‖z‖|) ^ M)
    {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    s * ∏ k, y ⟨k, c k⟩ ^ (-a k) ∈ chartQ y c := by sorry
