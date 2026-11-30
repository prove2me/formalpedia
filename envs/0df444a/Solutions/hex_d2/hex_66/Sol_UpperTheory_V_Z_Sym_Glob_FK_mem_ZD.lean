-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.mem_ZD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:30.992525+00:00
-- url     : https://prove2.me/submissions/4cb6e798-9575-44ec-9c91-45b84bb002ef

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_2f.hex_21.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_mt
import Theorems.hex_6c.hex_81.Thm_UpperTheory_V_Z_Sym_Glob_FK_mt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution [CharZero K] (hΔ : Δ ≠ 0) {c : K} (hc : c ≠ 0) (g : DX Δ) (h1 : mt g * qm ⟨0, c⟩ 0 = qm ⟨0, c⟩ 0 * mt g)
    (h2 : mt g * qm 0 1 = qm 0 1 * mt g) : g ∈ ZD Δ := by
  have hs := shape_mt g
  have a01 := congrFun (congrFun h1 0) 1
  have b00 := congrFun (congrFun h2 0) 0
  have b01 := congrFun (congrFun h2 0) 1
  simp [qm, Matrix.mul_apply, Fin.sum_univ_two, QuadraticAlgebra.ext_iff] at a01 b00 b01
  have two : (2 : K) ≠ 0 := two_ne_zero
  have q01 : mt g 0 1 = 0 := by
    refine QuadraticAlgebra.ext ?_ ?_
    · have e : (2 * c) * (mt g 0 1).re = 0 := by linear_combination -a01.2
      simpa [two, hc] using e
    · have e : (2 * Δ * c) * (mt g 0 1).im = 0 := by linear_combination -a01.1
      simpa [two, hc, hΔ] using e
  have r10 : mt g 1 0 = 0 := by
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [← b00.1]; simp [q01]
    · rw [← b00.2]; simp [q01]
  have s11 : mt g 1 1 = mt g 0 0 := (QuadraticAlgebra.ext b01.1 b01.2).symm
  have pim : (mt g 0 0).im = 0 := by
    have e := congrArg QuadraticAlgebra.im hs.1
    rw [s11, QuadraticAlgebra.im_star] at e
    have e2 : 2 * (mt g 0 0).im = 0 := by linear_combination e
    simpa [two] using e2
  have hp : mt g 0 0 = algebraMap K (Lsq K Δ) (mt g 0 0).re :=
    QuadraticAlgebra.ext (by simp) (by simp [pim])
  have hre : (mt g 0 0).re ≠ 0 := by
    intro h0
    have e := congrFun (congrFun (show mt g * mt g⁻¹ = 1 by rw [← mt_mul, mul_inv_cancel]; rfl) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hp, h0, q01] at e
    have h3 := congrArg QuadraticAlgebra.re e
    have h11 : (1 : Lsq K Δ).re = 1 := rfl
    simp [h11] at h3
  rw [ZD, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  refine ⟨Units.mk0 _ hre, Units.ext (Matrix.ext fun i j => ?_)⟩
  fin_cases i <;> fin_cases j <;> simp
  · exact hp.symm
  · exact q01.symm
  · exact r10.symm
  · exact (s11.trans hp).symm
end UpperTheory.V.Z.Sym.Glob.FK
