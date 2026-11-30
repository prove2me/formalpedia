-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:35.204783+00:00
-- url     : https://prove2.me/submissions/f91e8c26-de70-4a97-b226-3bb25aa70939

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {X : Mat k r} (hX : inLie k r X) (t : ℝ) : NormedSpace.exp (t • X) ∈ GV k r := by
  have hX' : Xᴴ * Hpk k r + Hpk k r * X = 0 := hX
  have hH : Hpk k r * Hpk k r = 1 := hpk_sq
  have hHi : (Hpk k r)⁻¹ = Hpk k r := Matrix.inv_eq_left_inv hH
  have hU : IsUnit (Hpk k r) := ⟨⟨Hpk k r, Hpk k r, hH, hH⟩, rfl⟩
  have h0 : Xᴴ * Hpk k r = -(Hpk k r * X) := eq_neg_of_add_eq_zero_left hX'
  have h1 : Xᴴ = -(Hpk k r * X * Hpk k r) := by
    calc Xᴴ = Xᴴ * Hpk k r * Hpk k r := by rw [Matrix.mul_assoc, hH, Matrix.mul_one]
      _ = -(Hpk k r * X * Hpk k r) := by rw [h0, Matrix.neg_mul]
  have hXc : t • Xᴴ = Hpk k r * (-(t • X)) * (Hpk k r)⁻¹ := by
    rw [hHi, h1, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_smul, Matrix.smul_mul]
  have hE : (NormedSpace.exp (t • X))ᴴ = Hpk k r * NormedSpace.exp (-(t • X)) * Hpk k r := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hXc,
      Matrix.exp_conj _ _ hU, hHi]
  have hc : Commute (-(t • X)) (t • X) := (Commute.refl _).neg_left
  have hE2 : NormedSpace.exp (-(t • X)) * NormedSpace.exp (t • X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  show (NormedSpace.exp (t • X))ᴴ * Hpk k r * NormedSpace.exp (t • X) = Hpk k r
  rw [hE]
  calc Hpk k r * NormedSpace.exp (-(t • X)) * Hpk k r * Hpk k r * NormedSpace.exp (t • X)
      = Hpk k r * (NormedSpace.exp (-(t • X)) * NormedSpace.exp (t • X)) := by
        rw [Matrix.mul_assoc (Hpk k r * _) (Hpk k r), hH, Matrix.mul_one, Matrix.mul_assoc]
    _ = Hpk k r := by rw [hE2, Matrix.mul_one]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
