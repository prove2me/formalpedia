-- Prove2me | Theorems.hex_0e.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_abs_le_expand
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_le_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:23:03.500679+00:00
-- url     : https://prove2.me/theorems/0ee06a88-29a4-575f-b81d-f13df8364105
-- title:
--   Coeff Word: abs le expand
-- statement:
--   The Coeff Word construction uses the abs le expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L19-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean#L19-L64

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

theorem GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_le_expand {Λ : Type*} {m : ℕ} (T : Λ → Λ) (H : Λ) (Good : Λ → Prop) (G : (Fin m → Λ) → ℝ)
    (hadd : ∀ (L : Fin m → Λ) (i : Fin m) (C : Λ), (∀ j, Good (L j)) → Good C →
      G (Function.update L i (T C)) = G (Function.update L i C) + G (Function.update L i H))
    (hT : ∀ C, Good C → Good (T C)) (hH : Good H) (E : Fin m → Λ) (hE : ∀ i, Good (E i)) (M : ℝ)
    (hM : ∀ L : Fin m → Λ, (∀ i, L i = H ∨ L i = T (E i)) → |G L| ≤ M) :
    |G E| ≤ 2 ^ m * M := by sorry
