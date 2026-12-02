-- Prove2me | Theorems.hex_46.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_short_integers
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.exists_short_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:08.328153+00:00
-- url     : https://prove2.me/theorems/4621a2fe-0374-5699-b13f-0c4f372d011d
-- title:
--   Cusp: exists short integers
-- statement:
--   The Cusp construction uses the exists short integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmFieldSmallIntegralBasis.lean#L128-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmFieldSmallIntegralBasis.lean#L128-L175

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_76.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIndependentLeOfDualMin
import Definitions.hex_74.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField.InfinitePlace NumberField.mixedEmbedding Module GroundTheory.Global
open scoped ComplexConjugate nonZeroDivisors Classical
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.exists_short_integers :
    ∃ a : Fin (finrank ℚ K) → 𝓞 K, LinearIndependent ℚ (fun i => (a i : K)) ∧
      ∀ i (σ : K →+* ℂ), ‖σ (a i)‖ ≤ finrank ℚ K * rootDiscr K := by sorry
