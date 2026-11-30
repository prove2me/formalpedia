-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.subst_substInv_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:50.008838+00:00
-- url     : https://prove2.me/submissions/3ac805d5-1ed6-4d84-8a10-8851177c6da3

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
private theorem powerSeries_algHom_C_eq (α : PowerSeries O →ₐ[O] PowerSeries O) (c : O) : α (C c) = C c := by
  have h : (C c : PowerSeries O) = algebraMap O (PowerSeries O) c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  rw [h, AlgHom.commutes]
private theorem X_pow_dvd_algHom_sub_of_X_eq (α β : PowerSeries O →ₐ[O] PowerSeries O) (hX : α X = β X)
    (h0 : constantCoeff (α X) = 0) (n : ℕ) (f : PowerSeries O) :
    (X : PowerSeries O) ^ n ∣ α f - β f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, c, hf⟩ : ∃ (g : PowerSeries O) (c : O), f = X * g + C c :=
      ⟨_, _, eq_X_mul_shift_add_const f⟩
    subst hf
    have key : α (X * g + C c) - β (X * g + C c) = α X * (α g - β g) := by
      rw [map_add, map_add, map_mul, map_mul, powerSeries_algHom_C_eq α, powerSeries_algHom_C_eq β, ← hX]; ring
    rw [key, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr h0) (ih g)
private theorem algHom_apply_eq_of_X_eq (α β : PowerSeries O →ₐ[O] PowerSeries O) (hX : α X = β X)
    (h0 : constantCoeff (α X) = 0) (f : PowerSeries O) : α f = β f := by
  rw [← sub_eq_zero]
  ext n
  have h := (X_pow_dvd_iff.mp (X_pow_dvd_algHom_sub_of_X_eq α β hX h0 (n + 1) f)) n (Nat.lt_succ_self n)
  rw [h, map_zero]
private theorem subst_X_apply_eq_self (f : PowerSeries O) : PowerSeries.subst (X : PowerSeries O) f = f := by
  have hX : HasSubst (X : PowerSeries O) := HasSubst.of_constantCoeff_zero' constantCoeff_X
  let β : PowerSeries O →ₐ[O] PowerSeries O := substAlgHom (R := O) hX
  have hβ : ∀ g : PowerSeries O, β g = PowerSeries.subst (X : PowerSeries O) g :=
    fun g => congrFun (coe_substAlgHom (R := O) hX) g
  have h1 : β X = (AlgHom.id O (PowerSeries O)) X := by
    rw [hβ, subst_X (R := O) hX, AlgHom.id_apply]
  have h0 : constantCoeff (β X) = 0 := by rw [hβ, subst_X (R := O) hX, constantCoeff_X]
  rw [← hβ, algHom_apply_eq_of_X_eq β (AlgHom.id O (PowerSeries O)) h1 h0 f, AlgHom.id_apply]
section Coordinate
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
end Coordinate
end DualFramesAlt.EigenUniformiser
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (f : PowerSeries O) :
    PowerSeries.subst (substInvOfIsUnit p hp1) (PowerSeries.subst p f) = f := by
  have hp : HasSubst p := HasSubst.of_constantCoeff_zero' hp0
  have hq : HasSubst (substInvOfIsUnit p hp1) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_substInvOfIsUnit p hp1)
  have key : PowerSeries.subst (substInvOfIsUnit p hp1) p = (X : PowerSeries O) :=
    subst_substInvOfIsUnit_right p hp0 hp1
  rw [subst_comp_subst_apply (R := O) hp hq, key, subst_X_apply_eq_self]
end DualFramesAlt.EigenUniformiser
