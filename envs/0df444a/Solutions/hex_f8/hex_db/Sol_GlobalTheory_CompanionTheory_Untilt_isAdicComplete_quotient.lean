-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.isAdicComplete_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:00:57.656393+00:00
-- url     : https://prove2.me/submissions/e35f6439-1bbb-4a1a-96d6-af57e5bc0672

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_9f.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicComplete
import Theorems.hex_db.hex_5f.Thm_GlobalTheory_CompanionTheory_Untilt_exists_lim_of_dvd
import Theorems.hex_fb.hex_b7.Thm_GroundTheory_PAdicHodge_smodEq_span_singleton_pow_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
namespace GlobalTheory.CompanionTheory.Untilt
theorem _root_.solution {R : Type*} [CommRing R] (p ξ : R)
    [IsAdicComplete (Ideal.span {p}) R] (h : ∀ (n : ℕ) (x : R), p ^ n ∣ ξ * x → p ^ n ∣ x) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) p}) (R ⧸ Ideal.span {ξ}) := by
  have hH : IsHausdorff (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) p}) (R ⧸ Ideal.span {ξ}) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : ∀ n : ℕ, ∃ y z, a = ξ * y + p ^ n * z := by
      intro n
      have hd := (smodEq_span_singleton_pow_iff _ _ _ _).1 (hx n)
      rw [sub_zero] at hd
      obtain ⟨c, hc⟩ := hd
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      have h0 : Ideal.Quotient.mk (Ideal.span {ξ}) (a - p ^ n * c') = 0 := by
        rw [map_sub, map_mul, map_pow, hc, sub_self]
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
      exact ⟨y, c', by linear_combination hy⟩
    choose y z hyz using h1
    have hy : ∀ n, p ^ n ∣ y (n + 1) - y n := fun n =>
      h n _ ⟨z n - p * z (n + 1), by linear_combination hyz n - hyz (n + 1)⟩
    obtain ⟨Y, hY⟩ := exists_lim_of_dvd p y hy
    have hz : a - ξ * Y = 0 := by
      refine IsHausdorff.haus' (I := Ideal.span {p}) _ fun n => ?_
      rw [smodEq_span_singleton_pow_iff, sub_zero]
      obtain ⟨c, hc⟩ := hY n
      exact ⟨ξ * c + z n, by linear_combination hyz n + ξ * hc⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨Y, sub_eq_zero.1 hz⟩)
  have hP : IsPrecomplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) p}) (R ⧸ Ideal.span {ξ}) := by
    refine ⟨fun f hf => ?_⟩
    have step : ∀ (n : ℕ) (x : R), Ideal.Quotient.mk (Ideal.span {ξ}) x = f n →
        ∃ y, Ideal.Quotient.mk (Ideal.span {ξ}) y = f (n + 1) ∧ p ^ n ∣ y - x := by
      intro n x hx
      obtain ⟨c, hc⟩ := (smodEq_span_singleton_pow_iff _ _ _ _).1 (hf (Nat.le_succ n))
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨x - p ^ n * c', ?_, ⟨-c', by ring⟩⟩
      rw [map_sub, map_mul, map_pow, hx, ← hc]
      ring
    obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (f 0)
    let G : ∀ n, {x : R // Ideal.Quotient.mk (Ideal.span {ξ}) x = f n} := fun n =>
      Nat.rec ⟨x0, hx0⟩ (fun n x => ⟨(step n x.1 x.2).choose, (step n x.1 x.2).choose_spec.1⟩) n
    have hG : ∀ n, p ^ n ∣ (G (n + 1)).1 - (G n).1 := fun n => (step n _ (G n).2).choose_spec.2
    obtain ⟨y, hy⟩ := exists_lim_of_dvd p (fun n => (G n).1) hG
    refine ⟨Ideal.Quotient.mk _ y, fun n => ?_⟩
    rw [smodEq_span_singleton_pow_iff]
    have := map_dvd (Ideal.Quotient.mk (Ideal.span {ξ})) (hy n)
    rwa [map_pow, map_sub, (G n).2] at this
  exact { hH, hP with }
end GlobalTheory.CompanionTheory.Untilt
