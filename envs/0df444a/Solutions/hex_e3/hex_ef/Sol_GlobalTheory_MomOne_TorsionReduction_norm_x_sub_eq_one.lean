-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.norm_x_sub_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:52:51.883813+00:00
-- url     : https://prove2.me/submissions/5db4dd4f-125a-4be0-b3e7-17f595b3fedb

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_fd.hex_c6.Thm_GlobalTheory_MomOne_TorsionReduction_norm_mul_le_of_mem
import Theorems.hex_df.hex_45.Thm_GlobalTheory_MomOne_TorsionReduction_quad_mem
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_TorsionIntegral_norm_three_le
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_UltrametricLineBounds_norm_three_le
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {W : Affine K} (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1) {x₁ x₂ y₁ y₂ : K}
    (k₁ : W.Equation x₁ y₁) (k₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) (i₁ : ‖x₁‖ ≤ 1) (i₂ : ‖x₂‖ ≤ 1)
    (i₃ : ‖W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂))‖ ≤ 1)
    (i₄ : ‖W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂))‖ ≤ 1) : ‖x₁ - x₂‖ = 1 := by
  have m₁ : W.a₁ ∈ intRing K := h₁
  have m₂ : W.a₂ ∈ intRing K := h₂
  have j₁ : x₁ ∈ intRing K := i₁
  have j₂ : x₂ ∈ intRing K := i₂
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : ∀ l : K, ‖W.addX x₁ x₂ l‖ ≤ 1 → l ∈ intRing K := fun l h =>
    quad_mem (b := W.a₁) (r := W.addX x₁ x₂ l + W.a₂ + x₁ + x₂) (by simp only [Affine.addX]; ring)
      m₁ (add_mem (add_mem (add_mem h m₂) j₁) j₂)
  have l₃ := hl _ i₃
  have l₄ := hl _ i₄
  have e₃ : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hd
  have e₄ : (y₁ - W.negY x₂ y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - W.negY x₂ y₂ := div_mul_cancel₀ _ hd
  generalize (y₁ - y₂) / (x₁ - x₂) = l at l₃ e₃
  generalize (y₁ - W.negY x₂ y₂) / (x₁ - x₂) = l' at l₄ e₄
  rw [Affine.negY] at e₄
  rw [Affine.equation_iff] at k₁ k₂
  have md : x₁ - x₂ ∈ intRing K := sub_mem j₁ j₂
  obtain ⟨α, mα, eα⟩ : ∃ α ∈ intRing K, W.a₃ + x₁ * W.a₁ + 2 * y₁ = (x₁ - x₂) * α :=
    ⟨l + l' + W.a₁, add_mem (add_mem l₃ l₄) m₁, by linear_combination -e₃ - e₄⟩
  obtain ⟨β, mβ, eβ⟩ : ∃ β ∈ intRing K,
      W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2 = (x₁ - x₂) * β := by
    refine ⟨l * l' + x₁ + x₁ + x₂ + W.a₂,
      add_mem (add_mem (add_mem (add_mem (mul_mem l₃ l₄) j₁) j₁) j₂) m₂, mul_left_cancel₀ hd ?_⟩
    linear_combination k₂ - k₁ - l' * (x₁ - x₂) * e₃ - (y₁ - y₂) * e₄
  let V : WeierstrassCurve K := ⟨W.a₁, W.a₂ + 3 * x₁, (x₁ - x₂) * α, (x₁ - x₂) * β, 0⟩
  have hV : (⟨1, x₁, 0, y₁⟩ : VariableChange K) • W = V := by
    ext
    · simp [V, variableChange_a₁]
    · simp [V, variableChange_a₂]
    · simp [V, variableChange_a₃, ← eα]
    · simp [V, variableChange_a₄, ← eβ]
    · simp only [V, variableChange_a₆, inv_one, Units.val_one]
      linear_combination -k₁
  have hΔ' : V.Δ = W.Δ := by rw [← hV, variableChange_Δ]; simp
  refine le_antisymm md ?_
  have ma : W.a₂ + 3 * x₁ ∈ intRing K := add_mem m₂ (mul_mem norm_three_le j₁)
  have e : V.Δ = (x₁ - x₂) * ((x₁ - x₂) * (-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x₁)) ^ 2 *
      (-(W.a₁ * α * β) + (W.a₂ + 3 * x₁) * α ^ 2 - β ^ 2) -
      8 * (x₁ - x₂) * (2 * β + W.a₁ * α) ^ 3 - 27 * (x₁ - x₂) ^ 2 * α ^ 4 +
      9 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x₁)) * (2 * β + W.a₁ * α) * (x₁ - x₂) * α ^ 2)) := by
    simp only [V, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [← hΔ, ← hΔ', e]
  refine norm_mul_le_of_mem ?_
  generalize W.a₂ + 3 * x₁ = a at ma
  generalize x₁ - x₂ = d at md
  have mb : W.a₁ ^ 2 + 4 * a ∈ intRing K := add_mem (pow_mem m₁ _) (mul_mem (ofNat_mem _ _) ma)
  have mc : 2 * β + W.a₁ * α ∈ intRing K := add_mem (mul_mem (ofNat_mem _ _) mβ) (mul_mem m₁ mα)
  exact mul_mem md (add_mem (sub_mem (sub_mem (mul_mem (neg_mem (pow_mem mb _))
    (sub_mem (add_mem (neg_mem (mul_mem (mul_mem m₁ mα) mβ)) (mul_mem ma (pow_mem mα _)))
      (pow_mem mβ _))) (mul_mem (mul_mem (ofNat_mem _ _) md) (pow_mem mc _)))
    (mul_mem (mul_mem (ofNat_mem _ _) (pow_mem md _)) (pow_mem mα _)))
    (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ _) mb) mc) md) (pow_mem mα _)))
end GlobalTheory.MomOne.TorsionReduction
