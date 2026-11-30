-- Prove2me | solution 1 for DensityHalesJewett.density_half_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:17.710395+00:00
-- url     : https://prove2.me/submissions/95eeec2a-aa76-439b-b912-3944df721c1d

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Theorems.hex_24.hex_e8.Thm_DensityHalesJewett_density_ge_threshold


set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hf₁ : ∀ x, f x ≤ 1) (havg : θ ≤ 𝔼 x : X, f x) :
    θ / 2 ≤ ((Finset.univ.filter fun x ↦ θ / 2 ≤ f x).dens : ℝ) := by
  refine le_trans ?_
    (density_ge_threshold f θ (θ / 2) hf₁ (by linarith) havg)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ / 2)]
  nlinarith [sq_nonneg (θ / 2)]
end DensityHalesJewett
