-- Prove2me | solution 1 for PositivityTheory.HtPt.Gh.exists_int_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:30.058732+00:00
-- url     : https://prove2.me/submissions/bb04e164-0c95-4d42-a80b-9821c1c32c72

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Theorems.hex_55.hex_3c.Thm_PositivityTheory_HtPt_Gh_mem_eig
import Theorems.hex_c1.hex_c9.Thm_PositivityTheory_HtPt_Gh_exists_lift
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.HtPt.Gh
theorem _root_.solution (E : Type) [Field E] [NumberField E] :
    ∃ (m : ℤ) (a : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → 𝓞 E), m ≠ 0 ∧
      ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] (ρ : 𝓞 E →+* Module.End K V)
        (χ : 𝓞 E →+* K),
        (∀ x, ∑ k, χ (a k) • ρ (RingOfIntegers.basis E k) x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ) ∧
        ∀ x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ, ∑ k, χ (a k) • ρ (RingOfIntegers.basis E k) x = (m : K) • x := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun q : Module.Free.ChooseBasisIndex ℤ (𝓞 E) × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      (integralBasis E).repr (HT.dualInt E q.1) q.2)
  choose n hn using hm
  have ha : ∀ k, ((∑ j, n (k, j) • RingOfIntegers.basis E j : 𝓞 E) : E) = ((m : ℤ) : E) * HT.dualInt E k := by
    intro k
    conv_rhs => rw [← (integralBasis E).sum_repr (HT.dualInt E k)]
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hn (k, j)
    simp only [eq_intCast, zsmul_eq_mul] at h
    rw [map_zsmul, ← integralBasis_apply, ← Int.cast_smul_eq_zsmul ℚ, h, mul_smul, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul]
  refine ⟨m, fun k => ∑ j, n (k, j) • RingOfIntegers.basis E j, nonZeroDivisors.coe_ne_zero m, ?_⟩
  intro K V _ _ _ _ ρ χ
  obtain ⟨σ, hσ⟩ := exists_lift χ
  have he : ∀ x, x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ ↔ x ∈ HT.eigSp ρ σ := fun x => by
    rw [mem_eig, HT.LatBasic.mem_eigSp]; simp only [hσ]
  have hT : ∀ x, ∑ k, χ (∑ j, n (k, j) • RingOfIntegers.basis E j) • ρ (RingOfIntegers.basis E k) x =
      ((m : ℤ) : K) • HT.eigProj ρ σ x := fun x => by
    simp only [HT.eigProj, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hσ, ha, map_mul, map_intCast]
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [hT]
    exact Submodule.smul_mem _ _ ((he _).2 (HT.LatBasic.eigProj_mem ρ σ x))
  · rw [hT, HT.LatBasic.eigProj_of_mem ((he _).1 hx)]
end PositivityTheory.HtPt.Gh
