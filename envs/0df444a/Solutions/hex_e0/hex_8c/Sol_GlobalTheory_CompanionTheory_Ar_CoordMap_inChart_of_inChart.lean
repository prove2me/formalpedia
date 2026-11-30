-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_of_inChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:48.194838+00:00
-- url     : https://prove2.me/submissions/8e18e525-a571-4a24-b214-4c6e5d71d71f

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ζ : Spec (CommRingCat.of Ω') ⟶ X'}
  {g : X' ⟶ X} {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (hd : Dominates ζ ξ g i) (hg : IsCptGen ζ) (w : Cpt ζ)
    (h : genPt ξ ⤳ g w.1) (c d : κ) (hdc : InChart ξ x d ⟨g w.1, h⟩)
    (hc : InChart ζ (fun k => i (x k)) c w) : InChart ξ x c ⟨g w.1, h⟩ := by
  obtain ⟨_, hreg, hunit⟩ := RegAtDom.regAt_dominates X Ω ξ X' Ω' ζ g i hd w
  have hxc : x c ≠ 0 := fun e => hc.1 (by simp [e])
  have hxd := hdc.1
  have hia : i (x c / x d) ≠ 0 := (map_ne_zero i).2 (div_ne_zero hxc hxd)
  have hu : unitAt ζ w (i (x c / x d)) := by
    refine ⟨hia, hreg _ (hdc.2 c), ?_⟩
    have := hc.2 d
    rwa [← map_div₀, ← inv_div, map_inv₀] at this
  obtain ⟨-, -, hinv⟩ := hunit hg _ (hdc.2 c) hu
  refine ⟨hxc, fun c' => ?_⟩
  have e : x c' / x c = x c' / x d * (x c / x d)⁻¹ := by field_simp
  rw [e]
  exact mul_mem (hdc.2 c') hinv
end GlobalTheory.CompanionTheory.Ar.CoordMap
