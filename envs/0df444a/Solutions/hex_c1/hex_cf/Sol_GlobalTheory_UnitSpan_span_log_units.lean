-- Prove2me | solution 1 for GlobalTheory.UnitSpan.span_log_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:25:45.814788+00:00
-- url     : https://prove2.me/submissions/6a73938a-4514-4a36-8037-8bd18f8a6bea

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning
import Theorems.hex_43.hex_5d.Thm_GlobalTheory_UnitSpan_injective_of_finite
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_UnitSpan_numberField_fractionRing
import Theorems.hex_ae.hex_a1.Thm_GlobalTheory_T_unit_log_span_trace_zero
import Theorems.hex_08.hex_58.Thm_GlobalTheory_T_unit_power_in_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan
namespace GlobalTheory.UnitSpan
theorem _root_.solution : ∀ (K : Type) [CommRing K] [IsDomain K] [CharZero K] [Module.Finite ℤ K] (c : (K →+* ℂ) → ℝ),
    (∀ τ, c ((starRingEnd ℂ).comp τ) = c τ) → ∑ᶠ τ, c τ = 0 →
    ∃ (m : ℕ) (a : Fin m → Kˣ) (r : Fin m → ℝ), ∀ τ, c τ = ∑ j, r j * Real.log (‖τ (a j : K)‖ ^ 2) := by
  intro K _ _ _ _ c hc hs
  haveI := numberField_fractionRing K
  let F := FractionRing K
  let ρ : (F →+* ℂ) → (K →+* ℂ) := fun σ => σ.comp (algebraMap K F)
  have hρ : Function.Bijective ρ := by
    constructor
    · intro σ₁ σ₂ h
      exact IsFractionRing.ringHom_ext (A := K) (K := F) fun x => RingHom.congr_fun h x
    · intro τ
      refine ⟨IsFractionRing.lift (A := K) (K := F) (injective_of_finite K τ), ?_⟩
      ext x
      exact IsFractionRing.lift_algebraMap (A := K) (K := F) (injective_of_finite K τ) x
  let e := Equiv.ofBijective ρ hρ
  have hs' : ∑ σ, c (ρ σ) = 0 := by
    rw [← finsum_eq_sum_of_fintype, ← hs]
    exact finsum_comp_equiv e
  obtain ⟨m, u, r, h⟩ := GlobalTheory.T.unit_log_span_trace_zero F (fun σ => c (ρ σ)) (fun σ => hc (ρ σ)) hs'
  choose k hk a ha using fun j => GlobalTheory.T.unit_power_in_order K F (u j)
  refine ⟨m, a, fun j => r j / k j, fun τ => ?_⟩
  obtain ⟨σ, rfl⟩ := hρ.2 τ
  rw [h σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ρ σ (a j : K) = σ ((u j : 𝓞 F) : F) ^ k j := by
    show σ (algebraMap K F (a j : K)) = _
    rw [ha j, map_pow]
  rw [this, norm_pow, ← pow_mul, mul_comm (k j) 2, pow_mul, Real.log_pow (‖σ ((u j : 𝓞 F) : F)‖ ^ 2) (k j)]
  have : (k j : ℝ) ≠ 0 := by exact_mod_cast (hk j).ne'
  field_simp
end GlobalTheory.UnitSpan
