-- Prove2me | solution 1 for GlobalTheory.exists_unique_place_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:26:11.320215+00:00
-- url     : https://prove2.me/submissions/cf08a87f-68c0-4b87-ab89-9efb0d727f7e

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAC
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemIntegralClosureOfMemSpan
import Theorems.hex_26.hex_e1.Thm_GlobalTheory_PlaceExt_le_val_pow_mul
import Theorems.hex_db.hex_00.Thm_GlobalTheory_PlaceExt_min_eq_of_le_sub
import Theorems.hex_d3.hex_aa.Thm_GlobalTheory_PlaceExt_ext_unique
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_PlaceExt_exists_ext
import Theorems.hex_2b.hex_bb.Thm_GlobalTheory_PlaceExt_maximalIdeal_eq_span
import Theorems.hex_d6.hex_a8.Thm_GlobalTheory_PlaceExt_exists_approx_base
import Theorems.hex_20.hex_98.Thm_GlobalTheory_PlaceExt_mem_integralClosure_of_mem_span
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_PlaceExt_algebraMap_eq_one_tmul
import Theorems.hex_ca.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_T0_HDiscVal_mem_integralClosure_iff
import Theorems.hex_04.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_T0_ValPl_algebraMap_OL_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open PlaceExt
namespace GlobalTheory
theorem _root_.solution : ∀ (R R' F F' : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [Module.Flat R R'] [IsLocalHom (algebraMap R R')] [Field F] [Algebra R F] [IsFractionRing R F] [Field F'] [Algebra R' F'] [IsFractionRing R' F'] [Algebra F F'] [Algebra R F'] [IsScalarTower R F F'] [IsScalarTower R R' F'], Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' → Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R R')) → ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L] [Algebra R L] [IsScalarTower R F L], (∀ x : F' ⊗[F] L, IsIntegral R' x ↔ x ∈ Submodule.span R' ((fun b : L => (1 : F') ⊗ₜ[F] b) '' (integralClosure R L : Set L))) → ∃ w' : ValPl.PlacesOver R L → AddValuation (F' ⊗[F] L) (WithTop ℤ), (∀ w (g : L), w' w ((1 : F') ⊗ₜ[F] g) = w.1 g) ∧ (∀ x : F' ⊗[F] L, IsIntegral R' x ↔ ∀ w, 0 ≤ w' w x) ∧ (∀ w (x : F' ⊗[F] L), 0 ≤ w' w x → ∃ g : L, 0 ≤ w.1 g ∧ 0 < w' w (x - (1 : F') ⊗ₜ[F] g)) ∧ ∀ (w : ValPl.PlacesOver R L) (u : AddValuation (F' ⊗[F] L) (WithTop ℤ)), (∀ g : L, u ((1 : F') ⊗ₜ[F] g) = w.1 g) → (∀ r : R', 0 ≤ u (algebraMap R' F' r ⊗ₜ[F] (1 : L))) → u = w' w := by
  intro R R' F F' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmax hres L _ _ _ _ _ _ hB
  haveI := integralClosure.isDedekindDomain R F L
  haveI := integralClosure.isFractionRing_of_finite_extension (A := R) F L
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (algebraMap R R' ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (maximalIdeal_eq_span hmax hϖ)
  let ι : L →+* F' ⊗[F] L :=
    (Algebra.TensorProduct.includeRight : L →ₐ[F] F' ⊗[F] L).toRingHom
  have hι : ∀ l, ι l = (1 : F') ⊗ₜ[F] l := fun _ => rfl
  let S : Subring (F' ⊗[F] L) := (integralClosure R' (F' ⊗[F] L)).toSubring
  let π : L := algebraMap R L ϖ
  have halg : ∀ r : R, algebraMap R' (F' ⊗[F] L) (algebraMap R R' r) = ι (algebraMap R L r) :=
    fun r => algebraMap_eq_one_tmul r
  have hR'S : ∀ r : R', algebraMap R' (F' ⊗[F] L) r ∈ S := fun r => isIntegral_algebraMap
  have hπ0 : π ≠ 0 := fun h =>
    hϖ.ne_zero (ValPl.algebraMap_OL_injective (F := F) (L := L) (by rw [map_zero]; exact h))
  have hπS : ι π ∈ S := halg ϖ ▸ hR'S _
  have hw1 : ∀ w : ValPl.PlacesOver R L, 1 ≤ w.1 π := by
    intro w
    have h : 0 < w.1 π := ((w.2.2 ϖ).2).2 hϖ.not_isUnit
    generalize w.1 π = a at h
    induction a using WithTop.recTopCoe with
    | top => exact le_top
    | coe a =>
      have : 0 < a := by exact_mod_cast h
      exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  have hS : ∀ (w : ValPl.PlacesOver R L) l, ι l ∈ S → 0 ≤ w.1 l := fun w l hl =>
    (HDiscVal.mem_integralClosure_iff R F l).1
      (mem_integralClosure_of_mem_span (R' := R') (F' := F') l ((hB _).1 hl)) w.1 w.2
  have hden : ∀ x, ∃ n : ℕ, ι π ^ n * x ∈ S := by
    intro x
    obtain ⟨⟨d, hd⟩, hx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors R') (Rₘ := F') x (Algebra.IsIntegral.isIntegral x)
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hd) hϖ'
    refine ⟨n, ?_⟩
    have hx' : algebraMap R' _ d * x ∈ S := by
      rw [← Algebra.smul_def]; exact hx
    have := S.mul_mem (hR'S (v⁻¹ : R'ˣ)) hx'
    rwa [← mul_assoc, ← map_mul, hv, Units.inv_mul_cancel_left, map_pow, halg] at this
  have happS : ∀ (m : ℕ), ∀ x ∈ S, ∃ l, ∃ b ∈ S, x - ι l = ι π ^ m * b := by
    intro m x hx
    have hx' := (hB x).1 hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨y, 0, S.zero_mem, by simp [hι]⟩
    | zero => exact ⟨0, 0, S.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, b, hb, h⟩ := hx
      obtain ⟨l', b', hb', h'⟩ := hy
      refine ⟨l + l', b + b', S.add_mem hb hb', ?_⟩
      rw [map_add]; linear_combination h + h'
    | smul a x hxs hx =>
      obtain ⟨l, b, hb, h⟩ := hx
      obtain ⟨r₀, r₁, hr⟩ := exists_approx_base hmax hres hϖ m a
      refine ⟨algebraMap R L r₀ * l, ι (algebraMap R L r₀) * b + algebraMap R' _ r₁ * x,
        S.add_mem (S.mul_mem (halg r₀ ▸ hR'S _) hb) (S.mul_mem (hR'S _) ((hB x).2 hxs)), ?_⟩
      rw [Algebra.smul_def, hr, map_add, map_mul, map_pow, halg, halg, map_mul]
      linear_combination ι (algebraMap R L r₀) * h
  have happ : ∀ x (m : ℕ), ∃ l, ∃ b ∈ S, x - ι l = ι π ^ m * b := by
    intro x m
    obtain ⟨n, hn⟩ := hden x
    obtain ⟨l, b, hb, h⟩ := happS (n + m) _ hn
    refine ⟨(π ^ n)⁻¹ * l, b, hb, ?_⟩
    have h1 : ι ((π ^ n)⁻¹) * ι π ^ n = 1 := by
      rw [← map_pow ι, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hπ0), map_one]
    rw [map_mul]
    linear_combination ι ((π ^ n)⁻¹) * h + (ι π ^ m * b - x) * h1
  choose w' hw' hw0 using fun w : ValPl.PlacesOver R L =>
    exists_ext ι S π w.1 hπ0 hπS (hw1 w) (hS w) happ hden
  have hnear : ∀ w x l (m : ℕ) b, b ∈ S → x - ι l = ι π ^ m * b → 0 ≤ w' w x → 0 ≤ w.1 l := by
    intro w x l m b hb h hx
    have h1 : 0 ≤ w' w (x - ι l) := h ▸ hw0 w _ (S.mul_mem (S.pow_mem hπS m) hb)
    have h2 := min_eq_of_le_sub (w' w) h1
    rw [min_eq_right hx, hw', eq_comm, min_eq_right_iff] at h2
    exact h2
  refine ⟨w', hw', fun x => ⟨fun hx w => hw0 w x hx, fun hx => ?_⟩, fun w x hx => ?_,
    fun w u hu hu0 => ?_⟩
  · obtain ⟨l, b, hb, h⟩ := happ x 0
    have hl : l ∈ integralClosure R L := (HDiscVal.mem_integralClosure_iff R F l).2
      fun w hw => hnear ⟨w, hw⟩ x l 0 b hb h (hx _)
    have hlS : ι l ∈ S := (hB _).2 (Submodule.subset_span ⟨l, hl, rfl⟩)
    have : x = ι l + b := by linear_combination h
    rw [this]
    exact S.add_mem hlS hb
  · obtain ⟨l, b, hb, h⟩ := happ x 1
    refine ⟨l, hnear w x l 1 b hb h hx, ?_⟩
    have := le_val_pow_mul (w' w) (t := ι π) (by rw [hw']; exact hw1 w) (hw0 w b hb) 1
    rw [← h] at this
    exact lt_of_lt_of_le (by norm_num) this
  · refine ext_unique ι S π w.1 (hw1 w) happ u (w' w) hu (hw' w) ?_ (hw0 w)
    intro x hx
    have hx' := (hB x).1 hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hu]
      exact (HDiscVal.mem_integralClosure_iff R F y).1 hy w.1 w.2
    | zero => simp
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (u.map_add x y)
    | smul a x _ hx =>
      rw [Algebra.smul_def, u.map_mul]
      exact add_nonneg (hu0 a) hx
end GlobalTheory
