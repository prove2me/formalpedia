-- Prove2me | Theorems.hex_05.hex_c0.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_CuspMeanBound_htInterior_and_htBoundary_iff
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound.htInterior_and_htBoundary_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:20:00.517133+00:00
-- url     : https://prove2.me/theorems/05c04d59-aee5-591b-acf7-16342d05f102
-- title:
--   Cusp Mean Bound: ht Interior and ht Boundary iff
-- statement:
--   The Cusp Mean Bound construction uses the ht Interior and ht Boundary iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/CuspMeanBound.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/CuspMeanBound.lean#L46-L56

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_f9.hex_6b.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
open NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II Ψ K J Ω W} (Hd : HodgeData Dc)
variable {w : ((Σ k, J k) → ℂ) → ℝ} {M : XModel Dc} (S : BoundedRegularisationSetting M Dc.Xo Hd.aMu w)

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound.htInterior_and_htBoundary_iff (Ch rd Lval : ℝ) :
    HtInterior Hd S Ch rd Lval ∧ HtBoundary Hd S Ch rd Lval ↔ HtLower Hd S Ch rd Lval fun _ => True := by sorry
