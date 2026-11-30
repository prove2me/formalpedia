-- Prove2me | Theorems.hex_37.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:08.205196+00:00
-- url     : https://prove2.me/theorems/37091a3f-e128-5b0a-aad9-75acd56c8b15
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val eq zero of mem span ff07814dd484: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val eq zero of mem span ff07814dd484 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val eq zero of mem span ff07814dd484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L240-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L240-L253

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F F' : HermLattice K i} {P : Ideal (MRing (stackedBlocks T))} [P.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484 {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) {k : Type} [Field k] (ρ : 𝓞 K →+* k)
    (hz : ∀ μ : 𝓞 K, ρ μ = 0 → algebraMap (𝓞 K) K μ • (b' c : Fin i → K) ∈ dualLattice F) {v : dualLattice F}
    (hv : v ∈ Submodule.span ℤ {v : dualLattice F | ∃ (μ : 𝓞 K) (φ : dualLattice F), ρ μ = 0 ∧
        (v : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K)}) : secVal P b v = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«secVal_eq_zero_of_mem_span» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484
