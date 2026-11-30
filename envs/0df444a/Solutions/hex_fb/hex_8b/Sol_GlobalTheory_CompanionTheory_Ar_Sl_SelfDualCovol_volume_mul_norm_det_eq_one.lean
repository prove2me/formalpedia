-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.volume_mul_norm_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:34.277434+00:00
-- url     : https://prove2.me/submissions/d8d7ca95-9056-440c-a5c2-227c455799c8

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
import Theorems.hex_98.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_re_dotProduct_star
import Theorems.hex_9f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_volume_fundamentalDomain_stdBasis
import Theorems.hex_16.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_det_ne_zero_of_pos
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_det_gram
import Theorems.hex_73.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_abs_det_gram_eq_one
import Theorems.hex_37.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_imForm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ),
      DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.IsHermitian →
      (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ k : ℤ, (l ⬝ᵥ Hm.mulVec (star l')).im = k) →
      (∀ w : Fin g → ℂ, (∀ l ∈ Λ, ∃ k : ℤ, (w ⬝ᵥ Hm.mulVec (star l)).im = k) → w ∈ Λ) →
      ∀ Fd : Set (Fin g → ℂ), IsAddFundamentalDomain Λ Fd volume →
        (volume Fd).toReal * ‖Hm.det‖ = 1 := by
  intro g Λ Hm hd hs _ hpos hint hself Fd hFd
  haveI := hd
  haveI : IsZLattice ℝ Λ := ⟨hs⟩
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let e := stdBasis g
  let b0 := Module.Free.chooseBasis ℤ Λ
  let b : Module.Basis (Σ _ : Fin g, Fin 2) ℤ Λ :=
    b0.reindex ((b0.ofZLatticeBasis ℝ Λ).indexEquiv e)
  let bR := b.ofZLatticeBasis ℝ Λ
  have hbR : ∀ i, bR i = (b i : Fin g → ℂ) := fun i => Module.Basis.ofZLatticeBasis_apply ℝ Λ b i
  have hval : (Subtype.val ∘ ⇑b) = ⇑bR := by
    funext i
    exact (hbR i).symm
  have hvol : (volume Fd).toReal = |e.det bR| := by
    have h1 := ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hFd
    have h2 := ZLattice.covolume_eq_det_mul_measureReal Λ volume b e
    rw [volume_fundamentalDomain_stdBasis, mul_one, hval] at h2
    rw [← h2, h1]
    rfl
  have hGdet : (Matrix.of fun i j => imForm Hm (bR i) (bR j)).det =
      (e.det bR) ^ 2 * Complex.normSq Hm.det :=
    det_gram e re_dotProduct_star Hm bR
  have hD : e.det bR ≠ 0 := (e.isUnit_det bR).ne_zero
  have hN : Complex.normSq Hm.det ≠ 0 := by
    simpa using det_ne_zero_of_pos hpos
  have hcomb : ∀ (w : Fin g → ℂ), (∀ j, ∃ k : ℤ, imForm Hm w (bR j) = k) →
      ∀ l ∈ Λ, ∃ k : ℤ, (w ⬝ᵥ Hm.mulVec (star l)).im = k := by
    intro w hw l hl
    choose k hk using hw
    have hl' : l = ∑ j, ((b.repr ⟨l, hl⟩ j : ℤ) : ℝ) • bR j := by
      conv_lhs => rw [← bR.sum_repr l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show bR.repr l j = _ from Module.Basis.ofZLatticeBasis_repr_apply ℝ Λ b ⟨l, hl⟩ j]
    refine ⟨∑ j, b.repr ⟨l, hl⟩ j * k j, ?_⟩
    rw [← imForm_apply]
    conv_lhs => rw [hl']
    simp [map_sum, hk]
  have hone := abs_det_gram_eq_one (imForm Hm) bR
    (by rw [hGdet]; exact mul_ne_zero (pow_ne_zero 2 hD) hN)
    (fun i j => by
      rw [hbR, hbR]
      exact hint _ (b i).2 _ (b j).2)
    (fun w hw i => by
      have hwΛ : w ∈ Λ := hself w (hcomb w hw)
      exact ⟨b.repr ⟨w, hwΛ⟩ i, Module.Basis.ofZLatticeBasis_repr_apply ℝ Λ b ⟨w, hwΛ⟩ i⟩)
  have hnn : 0 ≤ (e.det bR) ^ 2 * Complex.normSq Hm.det :=
    mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  rw [hGdet, abs_of_nonneg hnn, Complex.normSq_eq_norm_sq] at hone
  rw [hvol]
  have h0 : 0 ≤ |e.det bR| * ‖Hm.det‖ := by positivity
  refine (pow_eq_one_iff_of_nonneg h0 two_ne_zero).mp ?_
  rw [mul_pow, sq_abs]
  exact hone
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
