-- Prove2me | solution 1 for GlobalTheory.KeyFam.exists_point_of_perLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:48.65801+00:00
-- url     : https://prove2.me/submissions/6a2cf82e-fce4-43f3-b1bd-7abc31600b75

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegPreOfPolAV
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_3f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointOfPerLev
import Theorems.hex_44.hex_19.Thm_GlobalTheory_KeyFam_sqOf_of_siegPB
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0c.hex_31.Thm_GlobalTheory_KeyFam_per_add
import Theorems.hex_8e.hex_9e.Thm_GlobalTheory_Moduli_cube_of_isLB
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_exists_siegPre_of_polAV
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KeyFam
namespace GlobalTheory.KeyFam
theorem _root_.solution : Out.Laws → ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ (P : Out.PolAV (Sp ℂ)) (τ : Matrix (Fin h) (Fin h) ℂ) (lev : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ P.A)), PerLev P τ k lev → ∃ (p : Sp ℂ ⟶ F.X) (φ : P.A.left ⟶ F.univ.A.left), p ≫ F.s = spMap σ ∧ SqOf P F.univ p φ ∧ ∀ a, (lev a).left ≫ φ = p ≫ (F.univ.lev a).left := by
  intro hL h k K _ ζ σ F _ hk _ hζ P τ lev hP
  obtain ⟨hg, -, -, u, hΛ, hW, hlev⟩ := hP
  have hk₀ : k ≠ 0 := by omega
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk₀
  let ze : ℂˣ := Units.mk0 (Complex.exp (-(2 * Real.pi * Complex.I) / k)) (Complex.exp_ne_zero _)
  have hprim : IsPrimitiveRoot ze k := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    have := (Complex.isPrimitiveRoot_exp k hk₀).inv
    rw [← Complex.exp_neg, ← neg_div] at this
    exact this
  have add : ∀ x y, lev (x + y) = lev x * lev y := fun x y => by
    rw [hlev, hlev, hlev, per_add, smul_add, u.ex_add]
  have ex0 : u.ex 0 = 1 := (u.ker 0).2 u.Λ.zero_mem
  have pw : ∀ (z : Fin h → ℂ) (n : ℕ), u.ex ((n : ℂ) • z) = u.ex z ^ n := fun z n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, pow_zero, ex0]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, u.ex_add, ih, pow_succ]
  have tors : ∀ x, lev x ^ k = 1 := fun x => by
    rw [hlev, ← pw, smul_smul, mul_inv_cancel₀ hk', one_smul]
    exact (u.ker _).2 ((hΛ _).2 ⟨x, rfl⟩)
  have weil : ∀ x y, Out.WeilIs P.A P.L k (lev x) (lev y) (unitOn (ze ^ omegaStd x y)) := fun x y => by
    rw [hlev, hlev]
    refine hW k x y _ (Nat.pos_of_ne_zero hk₀) ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]
    congr 1
    ring
  obtain ⟨c, e, he, hc, hw, hl⟩ := GlobalTheory.exists_siegPre_of_polAV hL GlobalTheory.Moduli.cube_of_isLB K ℂ σ h k ζ ze P lev hg hk'
    hζ.symm hprim add tors weil
  have hd : Dense {x : Sp ℂ | (spMap σ x).asIdeal = ⊥} := by
    have : {x : Sp ℂ | (spMap σ x).asIdeal = ⊥} = Set.univ :=
      Set.eq_univ_of_forall fun x => Ideal.eq_bot_of_prime _ (h := (spMap σ x).isPrime)
    rw [this]
    exact dense_univ
  obtain ⟨p, hp, m⟩ := F.rep _ _ c inferInstance hd hc
  obtain ⟨φ, hφ, hl'⟩ := sqOf_of_siegPB P F.univ c p e hg hw m
  exact ⟨p, φ, hp, hφ, fun a => by rw [← hl a]; exact hl' a⟩
end GlobalTheory.KeyFam
