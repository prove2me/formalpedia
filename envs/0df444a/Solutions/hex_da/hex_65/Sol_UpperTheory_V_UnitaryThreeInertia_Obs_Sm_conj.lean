-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.Sm.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:14.612669+00:00
-- url     : https://prove2.me/submissions/235d4a53-787c-4613-8e80-7288ca5164e6

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_28.hex_da.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_mul_zero
import Theorems.hex_c3.hex_a0.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_zero_mul
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
namespace UpperTheory.V.UnitaryThreeInertia.Obs
namespace Sm
theorem _root_.solution (h : Sm ε) (η : D →* ℤˣ) (Ψ : D →* Oˣ) (g : D) (z : GG 3 R) (hz : z.right = η g)
    (hr : EntIn (maximalIdeal R) (z.mat - ((r0 η Ψ g).mat).map (algebraMap O R))) (Y : Matrix (Fin 3) (Fin 3) N) :
    z * h.ex Y = h.ex (act η Ψ g Y) * z := by
  have hD : ∀ Y' : Matrix (Fin 3) (Fin 3) N, ((r0 η Ψ g).mat).map (algebraMap O R) * Y'.map ε =
      (Matrix.of fun a b => ((Ψ g ^ wt a b : Oˣ) : O) • Y' a b).map ε *
        ((r0 η Ψ g).mat).map (algebraMap O R) := by
    intro Y'
    ext a b
    simp only [GG.mat, unitaryThreeReflection_left, tor_val, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, LinearMap.map_smul, Algebra.smul_def]
    rw [mul_right_comm, ← map_mul, ← Units.val_mul, ← _root_.zpow_add, wt, sub_add_cancel]
  have hT : ∀ Y' : Matrix (Fin 3) (Fin 3) N,
      z.mat * Y'.map ε = ((r0 η Ψ g).mat).map (algebraMap O R) * Y'.map ε := by
    intro Y'
    have hE := h.mul_zero hr Y'
    rwa [Matrix.sub_mul, sub_eq_zero] at hE
  have hT' : ∀ Y' : Matrix (Fin 3) (Fin 3) N,
      Y'.map ε * z.mat = Y'.map ε * ((r0 η Ψ g).mat).map (algebraMap O R) := by
    intro Y'
    have hE := h.zero_mul hr Y'
    rwa [Matrix.mul_sub, sub_eq_zero] at hE
  have key : ∀ Y' : Matrix (Fin 3) (Fin 3) N,
      z.mat * Y'.map ε = (Matrix.of fun a b => ((Ψ g ^ wt a b : Oˣ) : O) • Y' a b).map ε * z.mat := by
    intro Y'
    rw [hT, hD, hT']
  apply SemidirectProduct.ext
  · apply Units.ext
    simp only [SemidirectProduct.mul_left, Sm.ex, GG.ofGL, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, Units.val_mul, hz]
    change z.mat * _ = _ * z.mat
    rcases Int.units_eq_one_or (η g) with he | he
    · rw [he, sgnAct_one]
      change z.mat * (1 + Y.map ε) = (1 + (act η Ψ g Y).map ε) * z.mat
      have ha : act η Ψ g Y = Matrix.of fun a b => ((Ψ g ^ wt a b : Oˣ) : O) • Y a b := by
        ext a b
        simp [act, he]
      rw [mul_add, add_mul, mul_one, one_mul, key, ha]
    · rw [he, sgnAct_neg_one, theta_val]
      have hrev : ∀ b j : Fin 3, (b = j.rev) ↔ (j = b.rev) := fun b j => by
        constructor <;> rintro rfl <;> simp
      have hJ : ∀ M : Matrix (Fin 3) (Fin 3) R,
          Jmat R 3 * M * Jmat R 3 = Matrix.of fun a b => M a.rev b.rev := by
        intro M
        ext a b
        simp [Jmat, Matrix.mul_apply, hrev]
      have hinv : (((h.exGL Y)⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 1 - Y.map ε := rfl
      have h1 : (Matrix.of fun (a b : Fin 3) => (1 : Matrix (Fin 3) (Fin 3) R) a.rev b.rev) = 1 := by
        ext a b
        simp [Matrix.one_apply]
      have h2 : (Matrix.of fun (a b : Fin 3) => (Y.map ε)ᵀ a.rev b.rev) =
          (Matrix.of fun (a b : Fin 3) => Y b.rev a.rev).map ε := by
        ext a b
        simp
      have ha : (act η Ψ g Y).map ε =
          -(Matrix.of fun a b => ((Ψ g ^ wt a b : Oˣ) : O) •
            (Matrix.of fun (a b : Fin 3) => Y b.rev a.rev) a b).map ε := by
        ext a b
        simp [act, he]
      rw [hinv, Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul, hJ, hJ, h1, h2]
      change _ = (1 + (act η Ψ g Y).map ε) * z.mat
      rw [ha, mul_sub, mul_one, key, add_mul, one_mul, Matrix.neg_mul, ← sub_eq_add_neg]
  · simp [Sm.ex, GG.ofGL]
end Sm
end UpperTheory.V.UnitaryThreeInertia.Obs
