-- Prove2me | Theorems.hex_0f.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_IndependentCountBound_le_growth_of_frequently
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.le_growth_of_frequently
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:33:58.337509+00:00
-- url     : https://prove2.me/theorems/0f14c0ef-fc14-5a70-b72c-d60868513604
-- title:
--   Independent Count Bound: le growth of frequently
-- statement:
--   The Independent Count Bound construction uses the le growth of frequently property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L62-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormHeightCount.lean#L62-L123

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionHeightBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_e4.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsTowerBoundStatement
import Definitions.hex_b5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormTowerBoundStatement
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightZeroSectionMembershipStatement
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightCount
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_ThetaRational_growth
import Theorems.hex_a5.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_growth
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Plug.IndependentCountBound.le_growth_of_frequently {D δ k₀ : ℕ} (hδ : 0 < δ) (a : ℝ) (rk : ℕ → ℕ∞)
    (H : ∀ ε : ℝ, 0 < ε → ∃ᶠ τ : ℕ in atTop, ∃ n : ℕ, ((δ : ℝ) * a - ε) * (τ : ℝ) ^ D ≤ (D.factorial : ℝ) * n ∧
      (n : ℕ∞) ≤ (δ : ℕ∞) * rk (τ + k₀)) :
    ENNReal.ofReal a ≤ GlobalTheory.CompHt.growth D rk := by sorry
