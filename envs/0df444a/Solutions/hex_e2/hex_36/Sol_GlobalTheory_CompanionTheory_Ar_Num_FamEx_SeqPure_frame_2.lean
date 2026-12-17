-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure.frame
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:24:33.057633+00:00
-- url     : https://prove2.me/submissions/476c65d0-8fb9-4660-a53a-834efb395e03

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Definitions.hex_68.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure
open Module GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {Ω Li : Type} [Field Ω] [AddCommGroup Li] [Module Ω Li] {r : ℕ} {v : Fin r → Li}
    {V : Submodule Ω Li} (hv : LinearIndependent Ω v) (hs : Submodule.span Ω (Set.range v) = V) :
    (∀ a : Fin r → Ω, ∑ k, a k • v k ∈ V) ∧ (∀ e ∈ V, ∃ a : Fin r → Ω, ∑ k, a k • v k = e) ∧
      ∀ a b : Fin r → Ω, ∑ k, a k • v k = ∑ k, b k • v k → a = b := by
  refine ⟨fun a => ?_, fun e he => ?_, fun a b hab => ?_⟩
  · rw [← hs]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [← hs] at he
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 he
    exact ⟨c, hc⟩
  · have h0 := Fintype.linearIndependent_iff.1 hv (a - b) (by simp [sub_smul, Finset.sum_sub_distrib, hab])
    funext k; exact sub_eq_zero.1 (h0 k)
