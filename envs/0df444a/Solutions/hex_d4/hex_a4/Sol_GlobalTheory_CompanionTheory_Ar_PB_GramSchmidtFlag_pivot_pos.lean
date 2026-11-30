-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:44.676971+00:00
-- url     : https://prove2.me/submissions/4bd63c2f-a05d-4244-aef2-d0ed036fd2aa

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_a2.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_isHermitian
import Theorems.hex_7f.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_quad_gramOf
import Theorems.hex_e6.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_quad_diag_re
import Theorems.hex_23.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_sum_eq_sum_subtype
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_star_mul_real_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (j : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnit h.det) (k : Fin N)
    (hnk : N - j ≤ (k : ℕ))
    (hA : ∀ i m : Fin N, (i : ℕ) < N - j →
      gramOf (sigForm N j) h i m = if i = m then ((sigForm N j i : ℝ) : ℂ) else 0) :
    0 < (gramOf (sigForm N j) h k k).re := by
  by_contra hle
  push_neg at hle
  have hdneg : ∀ a : Fin N, (a : ℕ) < N - j → sigForm N j a = -1 := fun a ha => by
    simp [sigForm, ha]
  have hdpos : ∀ a : Fin N, N - j ≤ (a : ℕ) → sigForm N j a = 1 := fun a ha => by
    simp [sigForm, not_lt.2 ha]
  have hAH := gramOf_isHermitian (sigForm N j) h
  let M : Matrix {a : Fin N // (a : ℕ) < N - j} {a : Fin N // (a : ℕ) < N - j ∨ a = k} ℂ :=
    h.submatrix Subtype.val Subtype.val
  have hcard : Fintype.card {a : Fin N // (a : ℕ) < N - j} <
      Fintype.card {a : Fin N // (a : ℕ) < N - j ∨ a = k} := by
    refine Fintype.card_lt_of_injective_of_notMem
      (fun a => (⟨a.1, Or.inl a.2⟩ : {a : Fin N // (a : ℕ) < N - j ∨ a = k})) ?_
      (b := ⟨k, Or.inr rfl⟩) ?_
    · intro a b hab
      exact Subtype.ext (congrArg (fun s => s.1) hab)
    · rintro ⟨a, ha⟩
      have : (a.1 : Fin N) = k := congrArg (fun s => s.1) ha
      have h2 := a.2
      rw [this] at h2
      omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) (by simpa using hcard))
  have hMx : M *ᵥ x = 0 := by simpa using hx
  let y : Fin N → ℂ := fun a => if ha : (a : ℕ) < N - j ∨ a = k then x ⟨a, ha⟩ else 0
  have hyx : ∀ s : {a : Fin N // (a : ℕ) < N - j ∨ a = k}, y s = x s := by
    intro s
    simp only [y, dif_pos s.2]
  have hyS : ∀ a : Fin N, ¬ ((a : ℕ) < N - j ∨ a = k) → y a = 0 := by
    intro a ha
    simp only [y, dif_neg ha]
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx0
    ext s
    rw [← hyx s, h0]
    rfl
  have hz : ∀ a : Fin N, (a : ℕ) < N - j → (h *ᵥ y) a = 0 := by
    intro a ha
    have h1 := congrFun hMx ⟨a, ha⟩
    simp only [mulVec, dotProduct]
    rw [sum_eq_sum_subtype (fun b : Fin N => (b : ℕ) < N - j ∨ b = k) (fun b => h a b * y b)
      (fun b hb => by simp [hyS b hb])]
    simp only [mulVec, dotProduct] at h1
    rw [← show (0 : {a : Fin N // (a : ℕ) < N - j} → ℂ) ⟨a, ha⟩ = 0 from rfl, ← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hyx s]
    rfl
  have hz0 : h *ᵥ y ≠ 0 := by
    intro h0
    apply hy0
    have h1 : h⁻¹ *ᵥ (h *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul h hu, one_mulVec]
    rw [← h1, h0, mulVec_zero]
  have hpos : 0 < (star y ⬝ᵥ (gramOf (sigForm N j) h *ᵥ y)).re := by
    rw [quad_gramOf, quad_diag_re]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hz0
    have han : N - j ≤ (a : ℕ) := by
      by_contra hh
      exact ha (hz a (not_le.1 hh))
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
    · by_cases hb : (b : ℕ) < N - j
      · simp [hz b hb]
      · rw [hdpos b (not_lt.1 hb), one_mul]
        exact Complex.normSq_nonneg _
    · rw [hdpos a han, one_mul]
      exact Complex.normSq_pos.2 ha
  have hnonpos : (star y ⬝ᵥ (gramOf (sigForm N j) h *ᵥ y)).re ≤ 0 := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_nonpos fun a _ => ?_
    by_cases ha : (a : ℕ) < N - j
    · have h1 : (gramOf (sigForm N j) h *ᵥ y) a = ((-1 : ℝ) : ℂ) * y a := by
        simp only [mulVec, dotProduct, hA a _ ha, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, hdneg a ha]
      rw [h1, Pi.star_apply, star_mul_real_re]
      have := Complex.normSq_nonneg (y a)
      linarith
    · by_cases hak : a = k
      · rw [hak]
        have h1 : (gramOf (sigForm N j) h *ᵥ y) k = gramOf (sigForm N j) h k k * y k := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_eq_single k (fun b _ hb => ?_) (by simp)
          by_cases hbn : (b : ℕ) < N - j
          · have h2 := hAH.apply k b
            rw [hA b k hbn, if_neg hb] at h2
            rw [← h2]
            simp
          · rw [hyS b (by tauto)]
            simp
        have hre : gramOf (sigForm N j) h k k = (((gramOf (sigForm N j) h k k).re : ℝ) : ℂ) :=
          (hAH.coe_re_apply_self k).symm
        rw [h1, hre, Pi.star_apply, star_mul_real_re]
        exact mul_nonpos_of_nonpos_of_nonneg hle (Complex.normSq_nonneg _)
      · have hya : y a = 0 := hyS a (by tauto)
        simp [Pi.star_apply, hya]
  exact absurd hpos (not_lt.2 hnonpos)
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
