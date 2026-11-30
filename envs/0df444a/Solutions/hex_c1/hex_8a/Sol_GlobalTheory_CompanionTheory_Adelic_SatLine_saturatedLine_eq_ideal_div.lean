-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.SatLine.saturatedLine_eq_ideal_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:43.171571+00:00
-- url     : https://prove2.me/submissions/0c75e442-31e7-4008-9b6a-472991e49168

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Theorems.hex_1e.hex_d8.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_smul_field
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_smul_coord
import Theorems.hex_64.hex_6c.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_smul_mem
import Theorems.hex_a3.hex_e7.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_denominator
import Theorems.hex_59.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IdealIndexPlaces_genIndex_ideal_8d3b6b12661a
import Theorems.hex_a6.hex_f3.Thm_UpperTheory_Reformulated_B_P6_r03a_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
namespace GlobalTheory.CompanionTheory.Adelic.SatLine
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : Submodule (𝓞 K) (Fin n → K)), M.FG →
      Submodule.span K (M : Set (Fin n → K)) = ⊤ → ∀ v : Fin n → K, v ≠ 0 →
      ∃ (I : Ideal (𝓞 K)) (d : 𝓞 K), I ≠ ⊥ ∧ d ≠ 0 ∧ (∀ t ∈ I, ((t : K) / (d : K)) • v ∈ M) ∧
        genIndex (M ⊓ (Submodule.span K (Set.range fun _ : Fin 1 => v)).restrictScalars (𝓞 K)).toAddSubgroup
          (Submodule.span (𝓞 K) (Set.range fun _ : Fin 1 => v)).toAddSubgroup =
        |((Algebra.norm ℚ (d : K) : ℚ) : ℝ)| / (I.absNorm : ℝ) := by
  intro K _ _ n M hM hspan v hv
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨d, hd, hden⟩ := exists_denominator hM j (v j)⁻¹
  have hdK : (d : K) ≠ 0 := fun h => hd (RingOfIntegers.ext h)
  let g : 𝓞 K →ₗ[𝓞 K] (Fin n → K) := LinearMap.toSpanSingleton (𝓞 K) _ ((d : K)⁻¹ • v)
  have hg_apply : ∀ t : 𝓞 K, g t = ((t : K) / (d : K)) • v := by
    intro t
    ext i
    simp only [g, LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_field, smul_eq_mul]
    rw [div_eq_mul_inv, mul_assoc]
  have hginj : Function.Injective g := by
    intro s t h
    have h1 := congrFun h j
    rw [hg_apply, hg_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact RingOfIntegers.ext ((div_left_inj' hdK).mp (mul_right_cancel₀ hj h1))
  let I : Ideal (𝓞 K) := M.comap g
  have hmemI : ∀ t, t ∈ I ↔ ((t : K) / (d : K)) • v ∈ M := fun t => by
    change g t ∈ M ↔ _
    rw [hg_apply]
  have hI : I ≠ ⊥ := by
    obtain ⟨c, hc, hcv⟩ := exists_smul_mem M (show v ∈ Submodule.span K (M : Set (Fin n → K)) by
      rw [hspan]; exact Submodule.mem_top)
    intro h
    have hcd : c * d ∈ I := by
      rw [hmemI]
      have e : (((c * d : 𝓞 K) : K) / (d : K)) • v = c • v := by
        ext i
        have : ((c * d : 𝓞 K) : K) = (c : K) * (d : K) := rfl
        rw [smul_coord, Pi.smul_apply, this, smul_eq_mul]
        field_simp
      rw [e]
      exact hcv
    rw [h, Ideal.mem_bot] at hcd
    exact mul_ne_zero hc hd hcd
  refine ⟨I, d, hI, hd, fun t ht => (hmemI t).1 ht, ?_⟩
  have hline : M ⊓ (Submodule.span K (Set.range fun _ : Fin 1 => v)).restrictScalars (𝓞 K) =
      Submodule.map g I := by
    ext x
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Set.range_const,
      Submodule.mem_span_singleton, Submodule.mem_map]
    constructor
    · rintro ⟨hx, c, rfl⟩
      obtain ⟨t, ht⟩ := hden _ hx
      have hc : (t : K) / (d : K) = c := by
        rw [← ht, Pi.smul_apply, smul_eq_mul]
        field_simp
      have hgt : g t = c • v := by rw [hg_apply, hc]
      exact ⟨t, (show g t ∈ M by rw [hgt]; exact hx), hgt⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, (t : K) / (d : K), (hg_apply t).symm⟩
  have hN : Submodule.span (𝓞 K) (Set.range fun _ : Fin 1 => v) =
      Submodule.map g (Ideal.span {d}) := by
    have e : g d = v := by rw [hg_apply, div_self hdK, one_smul]
    rw [Set.range_const, Ideal.span, Submodule.map_span, Set.image_singleton, e]
  have hd0 : (Ideal.span {d} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hd
  have hnorm : (((Ideal.span {d} : Ideal (𝓞 K))).absNorm : ℝ) =
      |((Algebra.norm ℚ (d : K) : ℚ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast,
      Algebra.coe_norm_int]
  rw [hline, hN, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup, genIndex,
    AddSubgroup.relIndex_map_map_of_injective _ _ hginj,
    AddSubgroup.relIndex_map_map_of_injective _ _ hginj, ← genIndex,
    IdealIndexPlaces.genIndex_ideal hI hd0, hnorm]
end GlobalTheory.CompanionTheory.Adelic.SatLine
