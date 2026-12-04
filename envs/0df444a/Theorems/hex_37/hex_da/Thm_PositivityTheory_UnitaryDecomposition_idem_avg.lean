-- Prove2me | Theorems.hex_37.hex_da.Thm_PositivityTheory_UnitaryDecomposition_idem_avg
-- name    : PositivityTheory.UnitaryDecomposition.idem_avg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:31:47.976876+00:00
-- url     : https://prove2.me/theorems/37da2dc2-38e4-5609-b018-e50b933b1ec3
-- title:
--   Unitary Decomposition: idem avg
-- statement:
--   The Unitary Decomposition construction uses the idem avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ContinuousEmb.lean#L16-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ContinuousEmb.lean#L16-L103

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
import Definitions.hex_d5.hex_c1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothVec
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S

theorem PositivityTheory.UnitaryDecomposition.idem_avg {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : G → K →L[ℂ] K)
    (hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)) (hadj : ∀ g x y, ⟪ρ g x, y⟫_ℂ = ⟪x, ρ g⁻¹ y⟫_ℂ) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => ρ g x) (φ : G → ℂ) (hφ : Integrable φ ν) (hsym : ∀ g, φ g⁻¹ = conj (φ g)) (κ : ℂ)
    (hconv : ∀ x, ∫ h, φ h * φ (h⁻¹ * x) ∂ν = κ * φ x) (b : K) :
    ∃ b' : K, (∀ a, ⟪b', a⟫_ℂ = ∫ h, φ h * ⟪b, ρ h a⟫_ℂ ∂ν) ∧ ⟪b', b'⟫_ℂ = κ * ⟪b', b⟫_ℂ := by sorry
