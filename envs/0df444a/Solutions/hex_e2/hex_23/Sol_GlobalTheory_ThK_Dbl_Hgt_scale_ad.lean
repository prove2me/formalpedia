-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Hgt.scale_ad
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:11:16.920584+00:00
-- url     : https://prove2.me/submissions/8a6f1304-27dd-4dc1-95fa-969ec3c7bd58

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_da.hex_3e.Thm_GlobalTheory_AdelicU_HeightProper_exists_compact_adeles
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_d3.hex_e9.Thm_GlobalTheory_Doubling_absEw_unitInf
import Theorems.hex_9c.hex_55.Thm_GlobalTheory_Doubling_hom_pos
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_Doubling_norm_inclR
import Theorems.hex_0a.hex_68.Thm_GlobalTheory_ThK_Dbl_Hgt_compact_bound
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_ThK_Dbl_Hgt_nnnorm_nat
import Theorems.hex_b8.hex_ce.Thm_GlobalTheory_ThK_Dbl_Hgt_scale_core
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
section Norm
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
end Norm
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (hF : IsTotallyReal F) {ρ : (AF F)ˣ} (r1 : ∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) (r2 : ∀ v, evFin F v ρ = 1) {Ω : Set (AF F)}
    (hΩ : IsCompact Ω) : ∃ (i₀ : ℕ) (C : Set (AF F)), IsCompact C ∧ (∀ i m : ℕ, m ≤ 2 ^ i → m * ρ.1 ^ (2 * i) ∈ C) ∧
      ∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω → absE F E u ≤ 2 ^ i₀ ∧ ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ absE F E u →
        ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ (j + i₀) ∧ ∃ x ∈ C, m * ρ.1 ^ (2 * (j + i₀)) = x * Algebra.norm (AF F) u.1 := by
  obtain ⟨c, R₀, c0, hc⟩ := compact_bound hΩ
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank F E = k + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨c', R, -, hR⟩ := compact_bound (hΩ.image (continuous_const_mul ((c : AF F) ^ (k + 1))))
  obtain ⟨C, hC, hC'⟩ := HeightProper.exists_compact_adeles (F := F) (fun _ => 1) 1
  have mem : ∀ a : AF F, (∀ w, ‖evInf F w a‖ ≤ 1) → (∀ v, ‖evFin F v a‖ ≤ 1) → a ∈ C := fun a h1 h2 =>
    hC' a h1 1 one_pos (by simp) (by simpa using h2)
  obtain ⟨i₀, hi⟩ := pow_unbounded_of_one_lt (max 1 R ^ Fintype.card (InfinitePlace F)) (one_lt_two (α := ℝ≥0))
  refine ⟨i₀, C ∪ (· * (c : AF F) ^ (k + 1)) '' C, hC.union (hC.image (continuous_mul_const _)), fun i m hm => .inl (mem _
    (fun w => ?_) fun v => ?_), fun u hu => ?_⟩
  · rw [← coe_nnnorm, NNReal.coe_le_one]
    rw [map_mul, map_pow, map_natCast, nnnorm_mul, nnnorm_pow, nnnorm_nat, r1, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hm.trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [map_mul, map_pow, map_natCast, r2, one_pow, mul_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  set u' := Units.map (inclR (F := F) (AF F)).toMonoidHom (Units.mk0 (c : E) (Nat.cast_ne_zero.2 c0.ne')) * u with hu'
  have e1 : absE F E u = absE F E u' := by rw [hu', map_mul, absE_inclR, one_mul]
  set ν : (AF F)ˣ := Units.map (Algebra.norm (AF F)) u'
  have e2 : ν.1 = (c : AF F) ^ (k + 1) * Algebra.norm (AF F) u.1 := by
    change Algebra.norm (AF F) (inclR (F := F) (AF F) (c : E) * u.1) = _
    rw [map_mul, norm_inclR, ← map_natCast (algebraMap F E), Algebra.norm_algebraMap, hk, map_pow, map_natCast]
  have e3 : absE F E u' = (∏ w, ‖evInf F w ν‖₊) * ∏ᶠ v, ‖evFin F v ν‖₊ := by
    simp only [absE_apply, absEv_unitFin, absEw_unitInf, IsTotallyReal.mult_eq, pow_one]; rfl
  have h1 : ∀ w, ‖evInf F w ν‖₊ ≤ max 1 R := fun w => ((hR _ ⟨_, hu, e2.symm⟩).1 w).trans (le_max_right _ _)
  have h2 : ∀ v, ‖evFin F v ν‖₊ ≤ 1 := fun v => by
    rw [← NNReal.coe_le_one, coe_nnnorm]
    rw [e2, map_mul, map_pow, map_natCast, pow_succ, mul_assoc, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (norm_nonneg _) ((hc _ hu).2 v)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [e1, e3]
    exact (mul_le_of_le_one_right' (finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') h2)).trans
      ((Finset.prod_le_pow_card _ _ _ fun w _ => h1 w).trans hi.le)
  · obtain ⟨m, m0, m1, m2, m3⟩ := scale_core r1 r2 ν (le_max_left _ _) h1 h2
      (by have := finite_mulSupport_absEv u'; simp only [absEv_unitFin] at this; exact this) (i := j + i₀) (by
        rw [← e3, ← e1, pow_add, mul_right_comm]
        refine hi.le.trans (le_mul_of_one_le_left' ?_)
        rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)] at hj
        exact_mod_cast hj)
    exact ⟨m, m0, m1, _, .inr ⟨_, mem _ m2 m3, rfl⟩, by
      beta_reduce
      rw [mul_assoc _ _ (Algebra.norm _ _), ← e2, Units.inv_mul_cancel_right]⟩
