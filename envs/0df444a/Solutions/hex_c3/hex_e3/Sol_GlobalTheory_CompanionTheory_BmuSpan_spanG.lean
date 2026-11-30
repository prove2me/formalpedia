-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuSpan.spanG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:33.954517+00:00
-- url     : https://prove2.me/submissions/9a7aa51d-6b27-49c2-a232-a8b466f1584c

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_1f.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfIwasawaLeviCartan
import Definitions.hex_ab.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SpanGenerators
import Theorems.hex_62.hex_0e.Thm_GlobalTheory_CompanionTheory_BmuSpan_lie_conj
import Theorems.hex_c8.hex_0b.Thm_GlobalTheory_CompanionTheory_BmuSpan_span_hq
import Theorems.hex_db.hex_c9.Thm_GlobalTheory_CompanionTheory_BmuDecomp_block_of_fix
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_CompanionTheory_BmuDecomp_fix_inv
import Theorems.hex_75.hex_28.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hpk_e
import Theorems.hex_7c.hex_8c.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hpk_es
import Theorems.hex_e7.hex_3d.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_e
import Theorems.hex_81.hex_e6.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_es
import Theorems.hex_11.hex_8d.Thm_GlobalTheory_CompanionTheory_BmuDecomp_hq_sq
import Theorems.hex_cc.hex_16.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_exists_inv
import Theorems.hex_e0.hex_e9.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.Bmu GlobalTheory.CompanionTheory.BmuDecomp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuSpan
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.BmuSpan
theorem _root_.solution : SpanG := by
  intro k r z P hk hΓ Y hY
  obtain ⟨hP, hf, ρ, -, hz⟩ := hΓ
  obtain ⟨Q, hPQ, hQP⟩ := iso_exists_inv hP hq_sq
  have hQ := iso_inv hP hPQ
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have bP := block_of_fix hP (fun a => ⟨hpk_e a, hpk_es a⟩) (fun a => ⟨hq_e a, hq_es a⟩) hf
  have bQ := block_of_fix hQ (fun a => ⟨hq_e a, hq_es a⟩) (fun a => ⟨hpk_e a, hpk_es a⟩)
    (fun a => ⟨fix_inv hQP (hf a).1, fix_inv hQP (hf a).2⟩)
  obtain ⟨B, A, C, lB, lA, lC, hB, hB0, hA, hC, e⟩ := span_hq hk (lie_conj hP hPQ hY)
  have col : ∀ j : Fin (2 * r + k + 1), (j.val < r ∨ r + k < j.val) → B *ᵥ bvec j = 0 := by
    intro j hj
    ext i
    simp only [bvec, mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    exact hB i j (fun h => by have := h.2; omega)
  have key : ∀ i j, (P * A * Q) i j = ∑ p, ∑ l, P i l * A l p * Q p j := by
    intro i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
  refine ⟨P * B * Q, P * A * Q, P * C * Q, ⟨lie_conj hQ hQP lB, fun a => ⟨?_, ?_⟩, ?_⟩,
    ⟨lie_conj hQ hQP lA, fun a i hi => ?_, fun i j hj1 hj2 hi => ?_⟩, ⟨lie_conj hQ hQP lC, fun i j h => ?_⟩, ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, fix_inv hQP (hf a).1, col _ (Or.inl a.isLt), mulVec_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, fix_inv hQP (hf a).2,
      col _ (Or.inr (by have := a.isLt; simp only [esI]; omega)), mulVec_zero]
  · have : B *ᵥ (bvec (wI k r 0) - bvec (wI k r (Fin.last k))) = 0 := by
      ext i
      simp only [mulVec_sub, bvec, mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Pi.sub_apply, hB0 i,
        sub_self]
    rw [hz, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one, ← mulVec_mulVec, this,
      mulVec_zero, smul_zero]
  · rw [key]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun l _ => ?_
    have ha := a.isLt
    by_cases hp : p = eI k r a
    · subst hp
      by_cases hl : a.val ≤ l.val
      · rw [hA l _ (fun h => by have := h.1.1; simp only [eI, Fin.lt_def] at this; omega)]; simp
      · have : i ≠ l := by rintro rfl; exact hl hi
        rw [(bP l (Or.inl (by omega)) i).1, if_neg this]; simp
    · rw [(bQ (eI k r a) (Or.inl ha) p).1, if_neg hp]; simp
  · rw [key]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hp : p.val < r ∨ r + k < p.val
    · have : j ≠ p := by rintro rfl; omega
      rw [(bQ p hp j).2, if_neg this]; simp
    · by_cases hl : r ≤ l.val
      · rw [hA l p (fun h => h.2 (by have := h.1.1; simp only [blk, Fin.lt_def] at *; omega))]; simp
      · have : i ≠ l := by rintro rfl; exact hl hi
        rw [(bP l (Or.inl (by omega)) i).1, if_neg this]; simp
  · have : P⁻¹ * (P * C * Q) * P = C := by
      rw [hinv]
      simp only [← Matrix.mul_assoc]
      rw [hQP, Matrix.one_mul, Matrix.mul_assoc, hQP, Matrix.mul_one]
    rw [this]
    exact hC i j h
  · rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, ← e]
    simp only [← Matrix.mul_assoc]
    rw [hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one]
end GlobalTheory.CompanionTheory.BmuSpan
