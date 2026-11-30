-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.selfDualBis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:57:12.411288+00:00
-- url     : https://prove2.me/submissions/1cb5f84b-2baa-478b-bf20-0c3999c36be1

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
import Theorems.hex_a5.hex_a5.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_first_period
import Theorems.hex_84.hex_f4.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_second_period
import Theorems.hex_0d.hex_67.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_sqrt_seven_pos
import Theorems.hex_8e.hex_ce.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_area_discriminant_seven_lattice
import Theorems.hex_5b.hex_d8.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_theta7_re
import Theorems.hex_92.hex_eb.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_theta7_im
import Theorems.hex_05.hex_61.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_stdH_apply
import Theorems.hex_f1.hex_2a.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_stdLat_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution : IsSelfDual (matH h7) (stdLat L7 (Fin 1)) := by
  have hmat : matH h7 = stdH L7 (Fin 1) := rfl
  rw [IsSelfDual, hmat]
  ext x
  constructor
  · intro hx
    refine (AddSubgroup.mem_pi _).mpr fun i _ => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hs2 : Real.sqrt 7 / 2 ≠ 0 := by have := sqrt_seven_pos; positivity
    have key : ∀ w : ℂ, altE (stdH L7 (Fin 1)) x (fun _ => w) = (x 0 * (starRingEnd ℂ) w).im / (Real.sqrt 7 / 2) := by
      intro w
      rw [altE, stdH_apply, Fin.sum_univ_one, area_discriminant_seven_lattice]
      have e : x 0 * ((Real.sqrt 7 / 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) w
          = (((Real.sqrt 7 / 2)⁻¹ : ℝ) : ℂ) * (x 0 * (starRingEnd ℂ) w) := by push_cast; ring
      rw [e, Complex.im_ofReal_mul, div_eq_inv_mul]
      ring
    obtain ⟨m₁, hm₁⟩ := hx (fun _ => L7.ω₁) ((AddSubgroup.mem_pi _).mpr fun _ _ => L7.ω₁_mem_lattice)
    obtain ⟨m₂, hm₂⟩ := hx (fun _ => L7.ω₂) ((AddSubgroup.mem_pi _).mpr fun _ _ => L7.ω₂_mem_lattice)
    rw [key, div_eq_iff hs2, period_lattice_disc_seven_first_period] at hm₁
    rw [key, div_eq_iff hs2, period_lattice_disc_seven_second_period, Complex.mul_im, Complex.conj_re, Complex.conj_im, theta7_re, theta7_im] at hm₂
    simp only [map_one, mul_one] at hm₁
    refine PeriodPair.mem_lattice.mpr ⟨-m₂, m₁, ?_⟩
    rw [period_lattice_disc_seven_first_period, period_lattice_disc_seven_second_period]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.one_re,
        Complex.one_im, theta7_re, theta7_im, mul_one, mul_zero, sub_zero]
      have h : (Real.sqrt 7 / 2) * ((-m₂ : ℤ) + (m₁ : ℝ) * (1 / 2) - (x 0).re) = 0 := by
        push_cast
        linear_combination hm₂ - (1 / 2) * hm₁
      have := (mul_eq_zero.mp h).resolve_left hs2
      push_cast at this ⊢
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.one_re,
        Complex.one_im, theta7_re, theta7_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      linarith
  · intro hx y hy
    exact stdLat_int L7 hx hy
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
