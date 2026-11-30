-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.inChart_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:34.776112+00:00
-- url     : https://prove2.me/submissions/e46f002c-ddb0-4e31-b96d-05960602ee42

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_0b.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_genMap_germ_val
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_regAt_of_inChart
import Theorems.hex_cb.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_RegAtMono_unitAt_of_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ M : Type} {x : κ → Ω} {w : M → Ω} {m₀ : M}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution (hT : CoordTie o ξ x) (hwo : ∀ m, w m ∈ (algebraMap o Ω).range)
    (h0 : w m₀ = 1) {c : κ} {m : M} (hxc : x c ≠ 0) (hwm : w m ≠ 0) {U : X.Opens}
    (hmem : ∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩) (hg : genPt ξ ∈ U)
    {f : Γ(X, U)} (hf : val U hg f = w m) (p : Cpt ξ) :
    InChart ξ (fun j : κ × M => w j.2 * x j.1) (c, m) p ↔
      ∃ hp : p.1 ∈ U, IsUnit (X.presheaf.germ U p.1 hp f) := by
  constructor
  · rintro ⟨-, hr⟩
    have hx : InChart ξ x c p := ⟨hxc, fun c' => by
      have h1 : w m * x c' / (w m * x c) ∈ regAt ξ p := hr (c', m)
      rwa [mul_div_mul_left _ _ hwm] at h1⟩
    have hp : p.1 ∈ U := (hmem p.1).2 ⟨p.2, hx⟩
    refine ⟨hp, ?_⟩
    obtain ⟨s, hs⟩ : (w m)⁻¹ ∈ regAt ξ p := by
      have h1 : w m₀ * x c / (w m * x c) ∈ regAt ξ p := hr (c, m₀)
      have e : w m₀ * x c / (w m * x c) = (w m)⁻¹ := by rw [h0]; field_simp
      rwa [e] at h1
    refine isUnit_iff_exists_inv.2 ⟨s, hT.gen.inj p ?_⟩
    rw [map_mul, map_one, hs, genMap_germ_val U hg p hp, hf, mul_inv_cancel₀ hwm]
  · rintro ⟨hp, hu⟩
    have hx : InChart ξ x c p := ((hmem p.1).1 hp).2
    refine ⟨mul_ne_zero hwm hxc, fun ⟨c', m'⟩ => ?_⟩
    have hinv : (w m)⁻¹ ∈ regAt ξ p := by
      have h1 := (RegAtMono.unitAt_of_isUnit ξ p hu).2.2
      rwa [genMap_germ_val U hg p hp, hf] at h1
    have e : w m' * x c' / (w m * x c) = w m' * (x c' / x c) * (w m)⁻¹ := by field_simp
    show w m' * x c' / (w m * x c) ∈ regAt ξ p
    rw [e]
    exact mul_mem (mul_mem (mem_regAt_of_inChart hT hwo hx m') (hx.2 c')) hinv
end GlobalTheory.CompanionTheory.Ar.CoordBase
