-- Prove2me | solution 1 for section5_wave_sum_product_integral
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:07:51.08829+00:00
-- url     : https://prove2.me/submissions/57cd8cc8-07b9-44dc-a9a3-dc883fd3d53b

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_4f.hex_58.Def_Section5Verified_Section5HermiteFoundations
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Mathlib
import Theorems.hex_97.hex_75.Thm_Aux_w_53_hermite_h1D_orthonormal_aux
section
set_option autoImplicit false

open MeasureTheory Aux_w_53_hermite

/-! The normalized Hermite functions and the derivative estimate required by Appendix D. -/









theorem section5_hermite_wave_orthonormal (j k : ℕ) :
    (∫ x : ℝ, section5_hermite_wave j x * section5_hermite_wave k x) =
      if j=k then 1 else 0 := by
  simp_rw [section5_hermite_wave_product]
  exact h1D_orthonormal_aux j k



































































end
set_option autoImplicit false
open MeasureTheory Aux_w_53_hermite
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (u : ι → ℕ) (v : κ → ℕ) :
    (∫ x : ℝ, (∑ i, a i*section5_hermite_wave (u i) x)*
      (∑ j, b j*section5_hermite_wave (v j) x)) =
      ∑ i, ∑ j, (a i*b j)*(if u i=v j then 1 else 0) := by
  have heq : (fun x => (∑ i, a i*section5_hermite_wave (u i) x)*
      (∑ j, b j*section5_hermite_wave (v j) x)) =
      fun x => ∑ i, ∑ j, (a i*b j)*
        (section5_hermite_wave (u i) x*section5_hermite_wave (v j) x) := by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (section5_hermite_wave_integrable_product _ _).const_mul _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ =>
    (section5_hermite_wave_integrable_product _ _).const_mul _)]
  simp_rw [integral_const_mul, section5_hermite_wave_orthonormal]
