-- Prove2me | solution 1 for GlobalTheory.Nef.PathJet.exists_lift_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:21:33.491076+00:00
-- url     : https://prove2.me/submissions/f86d0409-920e-4e0a-87c7-ae38263da62b

import Mathlib
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivCompM
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsRingHomModXPowSuccLift
import Theorems.hex_98.hex_9e.Thm_GlobalTheory_Nef_PathJet_ringHom_lift_sqZero
import Theorems.hex_77.hex_35.Thm_GlobalTheory_Nef_PathJet_ker_factor_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.Nef GlobalTheory.Nef.PathJet
open PowerSeries
namespace GlobalTheory.Nef.PathJet
theorem _root_.solution : ∀ (A B R : Type) [CommRing A] [CommRing B] [CommRing R] (π : B →+* A) (β : B →+* R), π.FormallySmooth → ∀ n : ℕ, 1 ≤ n → ∀ φ : A → PowerSeries R, GlobalTheory.Nef.PathJet.IsRingHomMod π β n φ → ∃ ψ : A → PowerSeries R, GlobalTheory.Nef.PathJet.IsRingHomMod π β (n + 1) ψ ∧ ∀ f, (PowerSeries.X : PowerSeries R) ^ n ∣ ψ f - φ f := by
  intro A B R _ _ _ π β hπ n hn φ hφ
  have hle : Ideal.span {(X : PowerSeries R) ^ (n + 1)} ≤ Ideal.span {(X : PowerSeries R) ^ n} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (Nat.le_succ n)
  have hs : Function.Surjective (Ideal.Quotient.factor hle) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, Ideal.Quotient.factor_mk hle x⟩
  have hc : (quotRingHom π β n φ hφ).comp π =
      (Ideal.Quotient.factor hle).comp ((Ideal.Quotient.mk _).comp ((C : R →+* PowerSeries R).comp β)) := by
    ext b
    change Ideal.Quotient.mk _ (φ (π b)) = Ideal.Quotient.factor hle (Ideal.Quotient.mk _ (C (β b)))
    rw [Ideal.Quotient.factor_mk, mk_eq_iff_X_pow_dvd]
    exact hφ.2.2.2 b
  obtain ⟨χ', h₁, h₂⟩ := ringHom_lift_sqZero π hπ _ hs (ker_factor_sq n hn hle) _ _ hc
  choose ψ hψ using fun f => Ideal.Quotient.mk_surjective (χ' f)
  refine ⟨ψ, ⟨fun f g => ?_, fun f g => ?_, ?_, fun b => ?_⟩, fun f => ?_⟩
  · rw [← mk_eq_iff_X_pow_dvd, map_mul, hψ, hψ, hψ, map_mul]
  · rw [← mk_eq_iff_X_pow_dvd, map_add, hψ, hψ, hψ, map_add]
  · rw [← mk_eq_iff_X_pow_dvd, map_one, hψ, map_one]
  · rw [← mk_eq_iff_X_pow_dvd, hψ, ← RingHom.comp_apply χ' π, h₂]; rfl
  · rw [← mk_eq_iff_X_pow_dvd, ← Ideal.Quotient.factor_mk hle, hψ, ← RingHom.comp_apply, h₁]; rfl
end GlobalTheory.Nef.PathJet
