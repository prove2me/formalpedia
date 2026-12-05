-- Prove2me | solution 1 for GlobalTheory.Mean4O.CalcModel.diag_zero_of_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:31.72805+00:00
-- url     : https://prove2.me/submissions/dcfa53dd-c5bc-45e4-9f15-5a4f02c88f3f

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Theorems.hex_85.hex_76.Thm_GlobalTheory_Mean4O_CalcModel_expand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel
theorem solution {J : Type} [Fintype J] {m : ℕ} (G : MultilinearMap ℝ (fun _ : Fin m => J → ℝ) ℝ)
    (h : ∀ n : J → ℤ, G (fun _ j => (n j : ℝ)) = 0) (a : J → ℝ) : G (fun _ => a) = 0 := by
  classical
  let P : MvPolynomial J ℝ := ∑ r : Fin m → J,
    (∏ k, MvPolynomial.X (r k)) * MvPolynomial.C (G fun k => Pi.single (r k) 1)
  have hP : ∀ a : J → ℝ, MvPolynomial.eval a P = G (fun _ => a) := by
    intro a
    rw [expand]
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have h0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
    choose n hn using fun j => hx j (Set.mem_univ j)
    obtain rfl : x = fun j => (n j : ℝ) := funext fun j => (hn j).symm
    rw [hP, h, map_zero]
  rw [← hP, h0, map_zero]
