-- Prove2me | solution 1 for Annulus.exists_band_of_mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:44.056777+00:00
-- url     : https://prove2.me/submissions/2e3c120a-f9a3-4387-92a5-8d7733751071

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution {Q : Plank} {w : ℝ} (hw : Q.width = w) {y p : Plane}
    (hy : y ∈ Q.carrier) (hp : inner ℝ p Q.n = inner ℝ y Q.n) :
    ∃ ν : Plane, ∃ o : ℝ, (ν = Q.n ∨ ν = -Q.n) ∧ inner ℝ p ν = o ∧
      ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ Q.carrier := by
  rw [Q.mem_carrier_iff, hw, abs_le] at hy
  rcases le_or_gt (inner ℝ y Q.n) Q.mid with h | h
  · refine ⟨Q.n, inner ℝ y Q.n, Or.inl rfl, hp, fun x h1 h2 => ?_⟩
    rw [Q.mem_carrier_iff, hw, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  · refine ⟨-Q.n, -inner ℝ y Q.n, Or.inr rfl, by rw [inner_neg_right, hp], fun x h1 h2 => ?_⟩
    rw [inner_neg_right] at h1 h2
    rw [Q.mem_carrier_iff, hw, abs_le]
    constructor <;> linarith [hy.1, hy.2]
end Annulus
