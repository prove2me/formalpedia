-- Prove2me | solution 1 for GlobalTheory.LocalUnitApproximation.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:18:46.281327+00:00
-- url     : https://prove2.me/submissions/e5be1199-42af-4127-bcd1-b6fcbc5dc48c

import Mathlib
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerTer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocalUnitApproximation
open NumberField
namespace GlobalTheory.LocalUnitApproximation
theorem _root_.solution : ∀ {K : Type} [inst : Field K] [NumberField K] {n : ℕ} (M : Submodule (NumberField.RingOfIntegers K) (Fin n → K)) {y : Fin n → K}, y ∈ Submodule.span K (↑M : Set (Fin n → K)) → ∃ (d : NumberField.RingOfIntegers K), d ≠ (0 : NumberField.RingOfIntegers K) ∧ d • y ∈ M := by
  intro K _ _ n M y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨d₁, hd₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, h₂⟩ := hz
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
    have e : (d₁ * d₂) • (x + z) = d₂ • (d₁ • x) + d₁ • (d₂ • z) := by
      rw [smul_add, mul_smul, mul_smul, smul_comm d₁ d₂ x]
    rw [e]
    exact M.add_mem (M.smul_mem _ h₁) (M.smul_mem _ h₂)
  | smul a x _ hx =>
    obtain ⟨d, hd, h⟩ := hx
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
    simp only at hnd
    have hden : (den : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero den
    refine ⟨(den : 𝓞 K) * d, mul_ne_zero hden hd, ?_⟩
    have e : ((den : 𝓞 K) * d) • (a • x) = num • (d • x) := by
      rw [← algebraMap_smul K ((den : 𝓞 K) * d) (a • x), ← algebraMap_smul K num (d • x),
        ← algebraMap_smul K d x, smul_smul, smul_smul]
      congr 1
      rw [map_mul, ← hnd]
      ring
    rw [e]
    exact M.smul_mem _ h
end GlobalTheory.LocalUnitApproximation
