-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.detNorm_aut_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:00.0441+00:00
-- url     : https://prove2.me/submissions/d9740ff0-752e-4de5-b8a3-5c54b708329f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution (hE : IsTotallyComplex E) {Λ : Submodule (𝓞 E) (Fin j → E)} (hΛ : Submodule.IsLattice E Λ)
    {γ : MatInf E j} (hγ : γ ∈ autGL E j Λ) (g : MatInf E j) : detNorm E j (γ * g) = detNorm E j g := by
  obtain ⟨γ', hγΛ, hγw⟩ := hγ

  have hstab : ∀ a : 𝓞 E, ∀ y ∈ Submodule.span ℚ (Λ : Set (Fin j → E)),
      (a : E) • y ∈ Submodule.span ℚ (Λ : Set (Fin j → E)) := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      refine Submodule.subset_span ?_
      have e1 : ((a : E) • x : Fin j → E) = a • x := algebraMap_smul E a x
      rw [e1]
      exact Λ.smul_mem a hx
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ q hx
  have hEstab : ∀ e : E, ∀ y ∈ Submodule.span ℚ (Λ : Set (Fin j → E)),
      e • y ∈ Submodule.span ℚ (Λ : Set (Fin j → E)) := by
    intro e y hy
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := ℚ)
      (nonZeroDivisors ℤ) e (Algebra.IsIntegral.isIntegral e)
    have hint : IsIntegral ℤ ((m : ℤ) • e) := by rwa [Submonoid.smul_def] at hm
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := hn ▸ nonZeroDivisors.coe_ne_zero m
    rw [← hn] at hint
    have h1 := hstab ⟨n • e, hint⟩ y hy
    have hn' : (n : E) ≠ 0 := Int.cast_ne_zero.2 hn0
    have h2 : e • y = ((n : ℚ)⁻¹) • (((⟨n • e, hint⟩ : 𝓞 E) : E) • y) := by
      funext i
      show e * y i = ((n : ℚ)⁻¹) • ((n • e) * y i)
      rw [Rat.smul_def, zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hn', one_mul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  have hspanQ : Submodule.span ℚ (Λ : Set (Fin j → E)) = ⊤ := by
    let M : Submodule E (Fin j → E) :=
      { carrier := Submodule.span ℚ (Λ : Set (Fin j → E))
        add_mem' := fun hx hy => Submodule.add_mem _ hx hy
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun e y hy => hEstab e y hy }
    have hle : Submodule.span E (Λ : Set (Fin j → E)) ≤ M :=
      Submodule.span_le.2 fun x hx => Submodule.subset_span hx
    rw [hΛ.span_eq_top] at hle
    exact eq_top_iff.2 fun x _ => hle Submodule.mem_top

  haveI : Module.Finite (𝓞 E) Λ := Module.Finite.iff_fg.2 hΛ.fg
  haveI : Module.Finite ℤ Λ := Module.Finite.trans (𝓞 E) Λ
  haveI : NoZeroSMulDivisors ℤ Λ :=
    Subtype.val_injective.noZeroSMulDivisors _ rfl fun c x => rfl
  haveI : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Λ
  let f : Λ →ₗ[ℤ] (Fin j → E) := Λ.subtype.toAddMonoidHom.toIntLinearMap
  have hvZ : LinearIndependent ℤ (fun k => (b k : Fin j → E)) :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hvQ : LinearIndependent ℚ (fun k => (b k : Fin j → E)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hvZ
  have hspv : ⊤ ≤ Submodule.span ℚ (Set.range fun k => (b k : Fin j → E)) := by
    rw [← hspanQ]
    refine Submodule.span_le.2 fun x hx => ?_
    have h1 : x ∈ Submodule.span ℤ (Set.range fun k => (b k : Fin j → E)) := by
      have h := Submodule.mem_map_of_mem (f := f) (b.mem_span ⟨x, hx⟩)
      rw [Submodule.map_span, ← Set.range_comp] at h
      exact h
    exact Submodule.span_le_restrictScalars ℤ ℚ _ h1
  let bQ := Module.Basis.mk hvQ hspv
  have hcoord : ∀ y : Λ, ∀ l, bQ.repr (y : Fin j → E) l = (b.repr y l : ℚ) := by
    intro y l
    have hy : (y : Fin j → E) = ∑ m, ((b.repr y m : ℚ)) • bQ m := by
      conv_lhs => rw [← b.sum_repr y]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Module.Basis.mk_apply, Int.cast_smul_eq_zsmul]
      rfl
    rw [hy, bQ.repr_sum_self]

  have hA'Λ : ∀ y ∈ Λ, (↑γ'⁻¹ : Matrix (Fin j) (Fin j) E) *ᵥ y ∈ Λ := by
    intro y hy
    refine (hγΛ _).1 ?_
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    exact hy
  let Fo : Λ →ₗ[𝓞 E] Λ := ((Matrix.toLin' (γ' : Matrix (Fin j) (Fin j) E)).restrictScalars (𝓞 E)).restrict
    (p := Λ) (q := Λ) fun y hy => (hγΛ y).2 hy
  let Go : Λ →ₗ[𝓞 E] Λ := ((Matrix.toLin' (↑γ'⁻¹ : Matrix (Fin j) (Fin j) E)).restrictScalars (𝓞 E)).restrict
    (p := Λ) (q := Λ) fun y hy => hA'Λ y hy
  let Fz : Λ →ₗ[ℤ] Λ := Fo.restrictScalars ℤ
  let Gz : Λ →ₗ[ℤ] Λ := Go.restrictScalars ℤ
  have hFG : Fz ∘ₗ Gz = LinearMap.id := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    show (γ' : Matrix (Fin j) (Fin j) E) *ᵥ ((↑γ'⁻¹ : Matrix (Fin j) (Fin j) E) *ᵥ (y : Fin j → E)) = y
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hmul : LinearMap.det Fz * LinearMap.det Gz = 1 := by
    rw [← LinearMap.det_comp, hFG, LinearMap.det_id]
  have hunit : IsUnit (LinearMap.det Fz) := ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  have hz := Int.isUnit_iff.1 hunit
  have hdetQ : LinearMap.det ((Matrix.toLin' (γ' : Matrix (Fin j) (Fin j) E)).restrictScalars ℚ) =
      ((LinearMap.det Fz : ℤ) : ℚ) := by
    rw [← LinearMap.det_toMatrix bQ, ← LinearMap.det_toMatrix b]
    rw [show ((LinearMap.toMatrix b b Fz).det : ℚ) =
      ((Int.castRingHom ℚ).mapMatrix (LinearMap.toMatrix b b Fz)).det from by rw [← RingHom.map_det]; rfl]
    congr 1
    ext l k
    rw [LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      Module.Basis.mk_apply]
    exact hcoord (Fz (b k)) l
  have hnorm : ((|Algebra.norm ℚ (γ' : Matrix (Fin j) (Fin j) E).det| : ℚ) : ℝ) = 1 := by
    have h1 : LinearMap.det ((Matrix.toLin' (γ' : Matrix (Fin j) (Fin j) E)).restrictScalars ℚ) =
        Algebra.norm ℚ (γ' : Matrix (Fin j) (Fin j) E).det := by
      rw [LinearMap.det_restrictScalars, LinearMap.det_toLin']
    rw [← h1, hdetQ]
    rcases hz with h | h <;> rw [h] <;> norm_num

  have hprod : ∏ w : InfinitePlace E, ‖(Matrix.of (γ w)).det‖ ^ 2 = 1 := by
    have h1 : ∀ w : InfinitePlace E,
        (Matrix.of (γ w)).det = w.embedding (γ' : Matrix (Fin j) (Fin j) E).det := by
      intro w
      rw [RingHom.map_det]
      congr 1
      ext a c
      exact hγw w a c
    have h2 : ∀ w : InfinitePlace E, w.mult = 2 := fun w => by
      unfold InfinitePlace.mult
      rw [if_neg (InfinitePlace.not_isReal_iff_isComplex.2 (hE.isComplex w))]
    simp_rw [h1, InfinitePlace.norm_embedding_eq]
    rw [← hnorm, ← InfinitePlace.prod_eq_abs_norm]
    simp_rw [h2]
  unfold detNorm
  have h3 : ∀ w, (Matrix.of ((γ * g) w)).det = (Matrix.of (γ w)).det * (Matrix.of (g w)).det :=
    fun w => by rw [← Matrix.det_mul]; rfl
  simp_rw [h3, norm_mul, mul_pow, Finset.prod_mul_distrib, hprod, one_mul]
end GlobalTheory.FlagBase.LeviInt
