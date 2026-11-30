-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.smooth_class_in_finite_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:51:29.747256+00:00
-- url     : https://prove2.me/submissions/0a7203e8-1ede-473e-8106-c075ab7f9dcc

import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Definitions.hex_fe.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_SmoothClassInFiniteOrder
import Theorems.hex_82.hex_29.Thm_PI_ComplexConjugateDerivative_good_id
import Theorems.hex_31.hex_0d.Thm_PI_ComplexConjugateDerivative_dLR_eq_ev
import Theorems.hex_7f.hex_ce.Thm_PI_ComplexConjugateDerivative_bsum_mul
import Theorems.hex_c7.hex_04.Thm_PI_ComplexConjugateDerivative_bsum_mono
import Theorems.hex_49.hex_5c.Thm_PI_ComplexConjugateDerivative_bsum_nonneg
import Theorems.hex_27.hex_09.Thm_PI_ComplexConjugateDerivative_expand
import Theorems.hex_8d.hex_12.Thm_PI_ComplexConjugateDerivative_basis_exists
import Theorems.hex_d5.hex_ae.Thm_PI_ComplexConjugateDerivative_cst_spec
import Theorems.hex_8f.hex_36.Thm_PI_ComplexConjugateDerivative_one_le_gN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution : C2.SmoothClassInFiniteOrder := by
  intro k r E _ _ A F hF m
  obtain ⟨N, e, c, K, hK, he, hc, hcK⟩ := basis_exists k r
  have hF0 : SS k r F := hF.1
  have hT : ∀ a b, 0 ≤ termT e K hF a b := fun a b =>
    mul_nonneg (pow_nonneg hK _) (bsum_nonneg e _ _ fun β => le_max_right _ _)
  unfold B.InCC B.CCle
  refine ⟨∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), termT e K hF a b, ?_, ?_⟩
  · intro g₀ hg₀
    obtain ⟨U, f', hU, hg₀U, hf', hfe⟩ := hF0 g₀ hg₀
    exact ⟨U, f', hU, hg₀U, hf'.of_le (by exact_mod_cast le_top), hfe⟩
  · intro u v hu hv hlen g hg
    have h1 := one_le_gN hg
    have hxs : ∀ X ∈ u ++ v, B.inLie k r X ∧ ∀ i, |c i X| ≤ K := by
      intro X hX
      rcases List.mem_append.1 hX with h | h
      · exact ⟨(hu X h).1, hcK X (hu X h)⟩
      · exact ⟨(hv X h).1, hcK X (hv X h)⟩
    have hexp := expand e c hK (fun i => (he i).1) hc
      (List.replicate u.length true ++ List.replicate v.length false) (u ++ v) (by simp) hxs id good_id F hF0 g hg
    simp only [id] at hexp
    rw [← dLR_eq_ev, List.length_append] at hexp
    have hw : B.gN g ^ (A - C2.B0 r * (m : ℝ)) ≤ B.gN g ^ (A - C2.B0 r * ((u.length : ℝ) + v.length)) := by
      apply Real.rpow_le_rpow_of_exponent_le h1
      have hB : 0 ≤ C2.B0 r := by unfold C2.B0; positivity
      have : ((u.length : ℝ) + v.length) ≤ m := by exact_mod_cast hlen
      nlinarith
    have hgN0 : 0 ≤ B.gN g ^ (A - C2.B0 r * ((u.length : ℝ) + v.length)) :=
      Real.rpow_nonneg (le_trans zero_le_one h1) _
    calc B.gN g ^ (A - C2.B0 r * (m : ℝ)) * ‖B.dLR u v F g‖
        ≤ B.gN g ^ (A - C2.B0 r * ((u.length : ℝ) + v.length)) * ‖B.dLR u v F g‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ B.gN g ^ (A - C2.B0 r * ((u.length : ℝ) + v.length)) *
          (K ^ (u.length + v.length) * bsum e (List.replicate u.length true ++ List.replicate v.length false)
            (fun β => ‖ev (List.replicate u.length true ++ List.replicate v.length false) β F g‖)) :=
          mul_le_mul_of_nonneg_left hexp hgN0
      _ = K ^ (u.length + v.length) * bsum e (List.replicate u.length true ++ List.replicate v.length false)
            (fun β => B.gN g ^ (A - C2.B0 r * ((u.length : ℝ) + v.length)) *
              ‖ev (List.replicate u.length true ++ List.replicate v.length false) β F g‖) := by
          rw [bsum_mul]; ring
      _ ≤ termT e K hF u.length v.length := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK _)
          apply bsum_mono
          intro β hβlen hβe
          have hl : β.length = u.length + v.length := by simpa using hβlen
          have hsplit : ev (List.replicate u.length true ++ List.replicate v.length false) β F =
              B.dLR (β.take u.length) (β.drop u.length) F := by
            rw [dLR_eq_ev, List.take_append_drop, List.length_take, List.length_drop,
              min_eq_left (by omega), show β.length - u.length = v.length by omega]
          rw [hsplit]
          have hunit : ∀ X ∈ β, B.unitLie k r X := fun X hX => by
            obtain ⟨i, rfl⟩ := hβe X hX
            exact he i
          refine le_trans ?_ (le_max_left _ _)
          have := cst_spec hF (β.take u.length) (β.drop u.length)
            (fun X hX => hunit X (List.mem_of_mem_take hX)) (fun X hX => hunit X (List.mem_of_mem_drop hX)) hg
          rwa [List.length_take, List.length_drop, min_eq_left (by omega),
            show β.length - u.length = v.length by omega] at this
      _ ≤ ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), termT e K hF a b := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (m + 1), termT e K hF a b)
            (fun a _ => Finset.sum_nonneg fun b _ => hT a b) (Finset.mem_range.2 (show u.length < m + 1 by omega)))
          exact Finset.single_le_sum (f := fun b => termT e K hF u.length b) (fun b _ => hT _ b)
            (Finset.mem_range.2 (show v.length < m + 1 by omega))
end PI.ComplexConjugateDerivative
