-- Prove2me | Theorems.hex_39.hex_da.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_StokesLimitBound_RegBoundUnit_regBound
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.RegBoundUnit.regBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:16:34.487195+00:00
-- url     : https://prove2.me/theorems/39dab135-6c26-57d5-a93e-d38a5a8c56f3
-- title:
--   Reg Bound Unit: reg Bound
-- statement:
--   The Reg Bound Unit construction uses the reg Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/StokesLimitBound.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/StokesLimitBound.lean#L60-L63

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_StokesLimitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} (H : HodgeData D)
  {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂] (Cd : CuspData D O abelian₂)
  {M : XModel D} (S : LogLogRegularisationSetting M D.Xo (muLine H)) (S' : BoundedRegularisationSetting M D.Xo H.aMu (cuspCorr H Cd))

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.RegBoundUnit.regBound {B : ℕ} {a : ℝ} (h : RegBoundUnit H Cd S' B a) : RegBound H Cd S' B a := by sorry
