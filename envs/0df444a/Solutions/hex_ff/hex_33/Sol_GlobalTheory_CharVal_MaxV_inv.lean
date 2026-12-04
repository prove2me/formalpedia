-- Prove2me | solution 1 for GlobalTheory.CharVal.MaxV.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:24.834584+00:00
-- url     : https://prove2.me/submissions/e8a58757-6727-4b6a-aa61-9a9b9442af24

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain in
open scoped Pointwise in
variable {E : Type} [Field E] [NumberField E] in
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)} in
private lemma valuation_lt_one_of_mem_span {S : Set E} (h : ∀ a ∈ S, P.valuation E a < 1) :
    ∀ a ∈ Submodule.span (𝓞 E) S, P.valuation E a < 1 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_lt_one
  | add x y _ _ hx hy => exact (Valuation.map_add _ x y).trans_lt (max_lt hx hy)
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (P.valuation_le_one r)).trans_lt hx
end GlobalTheory.CharVal
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
namespace GlobalTheory.CharVal
namespace _root_.GlobalTheory.CharVal.MaxV
theorem _root_.solution (h : _root_.GlobalTheory.CharVal.MaxV P I γ) (h0 : γ ≠ 0)
    (hIJ : I * J = 1) : _root_.GlobalTheory.CharVal.MaxV P J γ⁻¹ := by
  obtain ⟨a, ha, hγ⟩ := h.2
  have hle : ∀ b ∈ J, P.valuation E b ≤ γ⁻¹ := by
    intro b hb
    have hab : a * b ∈ (1 : Submodule (𝓞 E) E) := hIJ ▸ Submodule.mul_mem_mul ha hb
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 hab
    have h1 : γ * P.valuation E b ≤ 1 := by
      rw [← hγ, ← map_mul, ← hr]
      exact P.valuation_le_one r
    rwa [← mul_le_mul_iff_of_pos_left (zero_lt_iff.2 h0), mul_inv_cancel₀ h0]
  refine ⟨hle, ?_⟩
  by_contra hne
  push_neg at hne
  have hlt : ∀ b ∈ J, P.valuation E b < γ⁻¹ := fun b hb => lt_of_le_of_ne (hle b hb) (hne b hb)
  have hS : ∀ z ∈ (I : Set E) * (J : Set E), P.valuation E z < 1 := by
    intro z hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.1 hz
    rw [map_mul]
    calc P.valuation E u * P.valuation E w ≤ γ * P.valuation E w :=
          mul_le_mul' (h.1 u hu) le_rfl
      _ < γ * γ⁻¹ := mul_lt_mul_of_pos_left (hlt w hw) (zero_lt_iff.2 h0)
      _ = 1 := mul_inv_cancel₀ h0
  have h1 : (1 : E) ∈ I * J := by
    rw [hIJ]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  rw [Submodule.mul_eq_span_mul_set] at h1
  have := valuation_lt_one_of_mem_span hS 1 h1
  rw [map_one] at this
  exact lt_irrefl _ this
end _root_.GlobalTheory.CharVal.MaxV
end GlobalTheory.CharVal
