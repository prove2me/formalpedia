-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.length_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:24.455606+00:00
-- url     : https://prove2.me/submissions/d3c6840d-df3f-4bc0-a13e-7052df954e6d

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Theorems.hex_73.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_add_left
import Theorems.hex_69.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_add_right
import Theorems.hex_38.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_left
import Theorems.hex_a0.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (σ : E →+* E) (hσ : ∀ (φ : E →+* ℂ) (x : E), φ (σ x) = (starRingEnd ℂ) (φ x))
    (J : Matrix (Fin n) (Fin n) E)
    (hdef : ∀ (φ : E →+* ℂ) (x : Fin n → E), ∃ r : ℝ, 0 ≤ r ∧ φ (hform σ J x x) = r ∧ (r = 0 → x = 0))
    (L : Submodule (𝓞 E) (Fin n → E)) (hint : ∀ x ∈ L, ∃ a : 𝓞 E, (a : E) = hform σ J x x)
    (z : Fin n → E) (hzL : ∀ x ∈ L, hform σ J x z = 0 ∧ hform σ J z x = 0)
    (T : ℕ) (hT : 1 < T) (hz : (T : E) * hform σ J z z = 1)
    (y : Fin n → E) (hy : y ∈ L ⊔ Submodule.span (𝓞 E) {z}) (hyy : (T : E) * hform σ J y y = 1) :
    ∃ b : 𝓞 E, (∃ k : ℕ, 0 < k ∧ b ^ k = 1) ∧ y = (b : E) • z := by
  obtain ⟨x, hxL, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have haz : (a • z : Fin n → E) = algebraMap (𝓞 E) E a • z := (algebraMap_smul E a z).symm
  rw [haz] at hyy ⊢
  have hxz := hzL x hxL
  have hexp : hform σ J (x + algebraMap (𝓞 E) E a • z) (x + algebraMap (𝓞 E) E a • z) =
      hform σ J x x + σ (algebraMap (𝓞 E) E a) * algebraMap (𝓞 E) E a * hform σ J z z := by
    simp only [hform_add_left, hform_add_right, hform_smul_left, hform_smul_right, hxz.1, hxz.2]
    ring
  have key : (T : E) * hform σ J x x + σ (algebraMap (𝓞 E) E a) * algebraMap (𝓞 E) E a = 1 := by
    rw [hexp] at hyy
    linear_combination hyy - σ (algebraMap (𝓞 E) E a) * algebraMap (𝓞 E) E a * hz
  obtain ⟨c0, hc0⟩ := hint x hxL
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hemb : ∀ φ : E →+* ℂ, ‖φ (c0 : E)‖ < 1 ∧ ‖φ (algebraMap (𝓞 E) E a)‖ ≤ 1 ∧
      (‖φ (c0 : E)‖ = 0 → ‖φ (algebraMap (𝓞 E) E a)‖ = 1) := by
    intro φ
    obtain ⟨r, hr0, hr, -⟩ := hdef φ x
    have hk := congrArg φ key
    rw [map_add, map_mul, map_mul, hσ, map_natCast, map_one, hr, Complex.conj_mul'] at hk
    have hk' : (T : ℝ) * r + ‖φ (algebraMap (𝓞 E) E a)‖ ^ 2 = 1 := by exact_mod_cast hk
    have hc : ‖φ (c0 : E)‖ = r := by
      rw [hc0, hr, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hn0 := norm_nonneg (φ (algebraMap (𝓞 E) E a))
    have hTr : 0 ≤ (T : ℝ) * r := mul_nonneg (by linarith) hr0
    refine ⟨?_, ?_, ?_⟩
    · rw [hc]
      nlinarith [sq_nonneg ‖φ (algebraMap (𝓞 E) E a)‖]
    · nlinarith
    · intro h0
      rw [hc] at h0
      rw [h0, mul_zero, zero_add] at hk'
      exact (pow_eq_one_iff_of_nonneg hn0 two_ne_zero).1 hk'
  have hne : Nonempty (E →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card E ℂ]
    exact Module.finrank_pos
  obtain ⟨φ0⟩ := hne
  have hc0z : (c0 : E) = 0 := by
    by_contra hc
    obtain ⟨m, hm, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one E ℂ hc
      c0.isIntegral_coe (fun φ => (hemb φ).1.le)
    have h1 := congrArg (fun t => ‖φ0 t‖) hpow
    simp only [map_pow, norm_pow, map_one, norm_one] at h1
    have h2 : ‖φ0 (c0 : E)‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) (hemb φ0).1 hm.ne'
    linarith
  have hx0 : x = 0 := by
    obtain ⟨r, hr0, hr, hr0'⟩ := hdef φ0 x
    apply hr0'
    rw [← hc0, hc0z, map_zero] at hr
    exact_mod_cast hr.symm
  obtain ⟨m, hm, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one E ℂ
    (x := algebraMap (𝓞 E) E a) (by exact a.isIntegral_coe)
    (fun φ => (hemb φ).2.2 (by rw [hc0z, map_zero, norm_zero]))
  refine ⟨a, ⟨m, hm, ?_⟩, ?_⟩
  · apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow, hpow, map_one]
  · rw [hx0, zero_add]
end Formalism.L2.GlobalTheoryTheory.Br
