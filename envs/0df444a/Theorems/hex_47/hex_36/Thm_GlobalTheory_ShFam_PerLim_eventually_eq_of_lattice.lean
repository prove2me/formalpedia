-- Prove2me | Theorems.hex_47.hex_36.Thm_GlobalTheory_ShFam_PerLim_eventually_eq_of_lattice
-- name    : GlobalTheory.ShFam.PerLim.eventually_eq_of_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:16:51.195379+00:00
-- url     : https://prove2.me/theorems/473643cc-47c8-5302-9880-e0ca04759f8b
-- title:
--   Per Lim: eventually eq of lattice
-- statement:
--   The Per Lim construction uses the eventually eq of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsArcLiftPeriodsTendstoSpan.lean#L59-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsArcLiftPeriodsTendstoSpan.lean#L59-L116

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_e0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousLatticeVectorsAlongArcStatement
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_fb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArcLiftPeriodsTendstoSpan
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerLim

theorem GlobalTheory.ShFam.PerLim.eventually_eq_of_lattice {B La V : Type} [TopologicalSpace B] [AddCommGroup La] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : B → (La →+ V)) (hP : ∀ a, Continuous fun b => P b a)
    (b₀ : B) (hinj : Function.Injective (P b₀)) (hd : DiscreteTopology (P b₀).range)
    (hs : Submodule.span ℝ (Set.range (P b₀)) = ⊤) (a : B → La) (ha : Continuous fun b => P b (a b)) :
    ∀ᶠ b in 𝓝 b₀, a b = a b₀ := by sorry
