-- Prove2me | Theorems.hex_34.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_ResTop_isLiftSys_of_top
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Cj.ResTop.isLiftSys_of_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:14:20.863866+00:00
-- url     : https://prove2.me/theorems/34cb4b32-175e-51d6-8416-3da16d379ace
-- title:
--   Res Top: is Lift Sys of top
-- statement:
--   The Res Top construction uses the is Lift Sys of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BiholomorphicLiftSystem.lean#L49-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BiholomorphicLiftSystem.lean#L49-L108

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GlobalTheory.CompanionTheory.Ar.PB.Cj.ResTop

theorem GlobalTheory.CompanionTheory.Ar.PB.Cj.ResTop.isLiftSys_of_top {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P J : Ideal (MRing ι)} (hJ : J = ⊤) {e : ℕ} (R : AnLogRes P J e) {X : Type}
    [TopologicalSpace X] (A : FinHolAtlas e X) (g : X → R.X) (h : R.X → X)
    (hgh : ∀ y, g (h y) = y) (hhg : ∀ x, h (g x) = x) (hg : HoloMap A R.A g)
    (hh : HoloMap R.A A h) :
    IsLiftSys A P (fun x => g ⁻¹' R.U (g x)) (fun x y => R.lift (g x) (g y)) := by sorry
