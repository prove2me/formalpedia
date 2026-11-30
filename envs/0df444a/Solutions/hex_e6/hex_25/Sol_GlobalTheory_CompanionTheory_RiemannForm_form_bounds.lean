-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RiemannForm.form_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:45.084112+00:00
-- url     : https://prove2.me/submissions/2eeef7c3-2eaf-4284-b084-703b11b2d054

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
import Theorems.hex_1d.hex_6e.Thm_GlobalTheory_CompanionTheory_RiemannForm_mem_span_integer_kernel
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_CompanionTheory_RiemannForm_real_form
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm
namespace GlobalTheory.CompanionTheory.RiemannForm
theorem _root_.solution : ∀ (g : ℕ) (Bs : Matrix (Fin g) (Fin g) ℤ) (τ G : Matrix (Fin g) (Fin g) ℂ) (c : ℝ), 0 < c → (Bs.map (fun x : ℤ => (x : ℝ))).PosSemidef → τᵀ = τ → (∀ v : Fin g → ℝ, Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((τ.map Complex.im) *ᵥ v)) → G.IsHermitian → (∀ u u' v v' : Fin g → ℤ, Bs *ᵥ v = 0 → Bs *ᵥ v' = 0 → (((fun k => (u k : ℂ)) + τ *ᵥ (fun k => (v k : ℂ))) ⬝ᵥ G *ᵥ star ((fun k => (u' k : ℂ)) + τ *ᵥ (fun k => (v' k : ℂ)))).im = ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ)) → (∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) → G *ᵥ (fun k => (u k : ℂ)) = 0) → ∀ y : Fin g → ℂ, 0 ≤ (y ⬝ᵥ G *ᵥ star y).re ∧ (y ⬝ᵥ G *ᵥ star y).re ≤ c⁻¹ * ∑ i, ‖y i‖ ^ 2 ∧ ((y ⬝ᵥ G *ᵥ star y).re = 0 → y ∈ Submodule.span ℂ {p : Fin g → ℂ | ∃ u : Fin g → ℤ, (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) ∧ p = fun k => (u k : ℂ)}) := by
  intro g Bs τ G c hc hB hτ hpos hG hrel hker y
  classical
  have hBs : Bsᵀ = Bs := ToricBasis.symm_of_posSemidef hB
  set Br : Matrix (Fin g) (Fin g) ℝ := Bs.map (fun x : ℤ => (x : ℝ)) with hBrdef
  let S : Matrix (Fin g) (Fin g) ℝ := G.map Complex.re
  let Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im
  have hBr : Brᵀ = Br := by
    ext i j
    have := congrFun (congrFun hBs i) j
    simp only [transpose_apply] at this
    simp [hBrdef, this]

  have him : ∀ i j, (G i j).im = 0 := by
    intro i j
    have h := hrel (Pi.single i 1) (Pi.single j 1) 0 0 (by simp) (by simp)
    have e1 : ∀ a : Fin g, (fun k => (((Pi.single a 1 : Fin g → ℤ) k : ℤ) : ℂ)) = Pi.single a 1 := by
      intro a
      funext k
      by_cases hk : k = a
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have e0 : (fun k => (((0 : Fin g → ℤ) k : ℤ) : ℂ)) = 0 := by
      funext k
      simp
    simp only [e1, e0, mulVec_zero, add_zero] at h
    simpa using h
  have hGS : ∀ i j, G i j = (S i j : ℂ) := fun i j =>
    Complex.ext (by simp [S]) (by simp [S, him])
  have hS : Sᵀ = S := by
    ext i j
    have := hG.apply i j
    simp only [transpose_apply, S, map_apply]
    rw [← this]
    simp

  have hGim : ∀ (z : Fin g → ℂ) i, ((G *ᵥ z) i).im = (S *ᵥ (fun j => (z j).im)) i := by
    intro z i
    simp only [mulVec, dotProduct, Complex.im_sum, hGS, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hGre : ∀ (z : Fin g → ℂ) i, ((G *ᵥ z) i).re = (S *ᵥ (fun j => (z j).re)) i := by
    intro z i
    simp only [mulVec, dotProduct, Complex.re_sum, hGS, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

  have hSYK : ∀ v : Fin g → ℤ, Bs *ᵥ v = 0 →
      S *ᵥ (Y *ᵥ (fun k => (v k : ℝ))) = fun k => (v k : ℝ) := by
    intro v hv
    funext i
    have h := hrel (Pi.single i 1) 0 0 v (by simp) hv
    have e1 : (fun k => (((Pi.single i 1 : Fin g → ℤ) k : ℤ) : ℂ)) = Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have e2 : (fun j => ((star (τ *ᵥ (fun k => (v k : ℂ)))) j).im) =
        -(Y *ᵥ (fun k => (v k : ℝ))) := by
      funext j
      simp [mulVec, dotProduct, Y, Complex.im_sum]
    simp only [e1] at h
    simp only [Pi.zero_apply, Int.cast_zero, Complex.ofReal_zero] at h
    have e3 : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
    simp only [e3, mulVec_zero, add_zero, zero_add, single_one_dotProduct, zero_dotProduct,
      zero_sub] at h
    rw [hGim, e2, mulVec_neg] at h
    simp only [Pi.neg_apply, Int.cast_neg, neg_inj] at h
    rw [h]
  have hSY : ∀ n, Br *ᵥ n = 0 → S *ᵥ (Y *ᵥ n) = n := by
    intro n hn
    have hmem := mem_span_integer_kernel Bs hB n hn
    clear hn
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      exact hSYK v hv
    | zero => simp only [mulVec_zero]
    | add a b _ _ ha hb => simp only [mulVec_add, ha, hb]
    | smul t a _ ha => simp only [mulVec_smul, ha]

  have horth : ∀ j, ∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → (fun k => Bs k j) ⬝ᵥ v = 0 := by
    intro j v hv
    have h := congrFun hv j
    have hs : ∀ k, Bs k j = Bs j k := fun k => congrFun (congrFun hBs j) k
    simpa [mulVec, dotProduct, hs] using h
  have hmul : S * Br = 0 := by
    ext i j
    have h := congrArg Complex.re (congrFun (hker _ (horth j)) i)
    rw [hGre] at h
    simpa [mulVec, dotProduct, mul_apply, hBrdef] using h
  have hmul' : Br * S = 0 := by
    have h := congrArg transpose hmul
    rwa [transpose_mul, hS, hBr, transpose_zero] at h
  have hBS : ∀ y, Br *ᵥ (S *ᵥ y) = 0 := by
    intro y
    rw [mulVec_mulVec, hmul', zero_mulVec]

  let a : Fin g → ℝ := fun i => (y i).re
  let b : Fin g → ℝ := fun i => (y i).im
  have hQ : (y ⬝ᵥ G *ᵥ star y).re = a ⬝ᵥ S *ᵥ a + b ⬝ᵥ S *ᵥ b := by
    have e1 : (fun j => ((star y) j).re) = a := by
      funext j
      simp [a]
    have e2 : (fun j => ((star y) j).im) = -b := by
      funext j
      simp [b]
    simp only [dotProduct, Complex.re_sum, Complex.mul_re, hGre, hGim, e1, e2, mulVec_neg,
      Pi.neg_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, b]
    ring
  have hN : ∑ i, ‖y i‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨a0, a1, a2⟩ := real_form Br S Y c hc hS hBr hpos hSY hBS a
  obtain ⟨b0, b1, b2⟩ := real_form Br S Y c hc hS hBr hpos hSY hBS b
  have hspan : ∀ x : Fin g → ℝ, (∃ w, Br *ᵥ w = x) → (fun k => (x k : ℂ)) ∈
      Submodule.span ℂ {p : Fin g → ℂ | ∃ u : Fin g → ℤ,
        (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) ∧ p = fun k => (u k : ℂ)} := by
    rintro _ ⟨w, rfl⟩
    have h : (fun k => (((Br *ᵥ w) k : ℝ) : ℂ)) =
        ∑ j, (w j : ℂ) • (fun k => ((Bs k j : ℤ) : ℂ)) := by
      funext k
      simp [mulVec, dotProduct, hBrdef, Finset.sum_apply, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun k => Bs k j, horth j, rfl⟩)
  rw [hQ, hN]
  refine ⟨by linarith, ?_, fun h0 => ?_⟩
  · rw [le_inv_mul_iff₀ hc, mul_add]
    linarith
  · have ha0 : a ⬝ᵥ S *ᵥ a = 0 := by linarith
    have hb0 : b ⬝ᵥ S *ᵥ b = 0 := by linarith
    have hy : y = (fun k => (a k : ℂ)) + Complex.I • (fun k => (b k : ℂ)) := by
      funext k
      apply Complex.ext <;> simp [a, b]
    rw [hy]
    exact add_mem (hspan a (a2 ha0)) (Submodule.smul_mem _ _ (hspan b (b2 hb0)))
end GlobalTheory.CompanionTheory.RiemannForm
