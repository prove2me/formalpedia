-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.exists_sum_of_add_bar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:55.074185+00:00
-- url     : https://prove2.me/submissions/ad9cde78-0a9b-46c4-8007-13f2d0ea224e

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_pairing_of_sum
import Theorems.hex_b4.hex_e9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_form_eq
import Theorems.hex_06.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_of_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
theorem _root_.solution (w : 𝓞 E) (hw : w + bar E w = 1) (l : Exponent E Y) :
    ∃ (n : ℕ) (u v : Fin n × Fin n → Y),
      (∀ y y', l.form y y' =
        ∑ p, (y (u p) * bar E (y' (v p)) + y (v p) * bar E (y' (u p)))) ∧
      ∀ β : balancedForms E Y,
        pairing l β = ∑ p, (quad β (u p + v p) - quad β (u p) - quad β (v p)) := by
  obtain ⟨D⟩ := nonempty_dualSystem E Y
  have hmul : ∀ b c : 𝓞 E, bar E (b * c) = bar E b * bar E c := fun b c =>
    map_mul (IsCMField.ringOfIntegersComplexConj E) b c
  have hsum : ∀ (s : Finset (Fin D.n × Fin D.n)) (f : Fin D.n × Fin D.n → 𝓞 E),
      bar E (∑ p ∈ s, f p) = ∑ p ∈ s, bar E (f p) := fun s f =>
    map_sum (IsCMField.ringOfIntegersComplexConj E) f s
  have key : ∀ u v : Fin D.n × Fin D.n → Y,
      (∀ y y', l.form y y' = ∑ p, (y (u p) * bar E (y' (v p)) + y (v p) * bar E (y' (u p)))) →
      ∀ β : balancedForms E Y,
        pairing l β = ∑ p, (quad β (u p + v p) - quad β (u p) - quad β (v p)) := by
    intro u v hu β
    have hS : ∀ y y', l.form y y' = ∑ s, y (Sum.elim u v s) * bar E (y' (Sum.elim v u s)) := by
      intro y y'
      simp only [hu, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    rw [pairing_of_sum l β (Sum.elim u v) (Sum.elim v u) hS, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, quad, map_add, AddMonoidHom.add_apply]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hdec : ∀ y y', l.form y y' =
      ∑ p : Fin D.n × Fin D.n, (y (w • (l.form (D.y p.1) (D.y p.2) • D.e p.1)) * bar E (y' (D.e p.2)) +
        y (D.e p.2) * bar E (y' (w • (l.form (D.y p.1) (D.y p.2) • D.e p.1)))) := by
    intro y y'
    have h1 : l.form y y' =
        ∑ p : Fin D.n × Fin D.n, y (l.form (D.y p.1) (D.y p.2) • D.e p.1) * bar E (y' (D.e p.2)) :=
      D.form_eq l y y'
    have h2 : l.form y y' =
        ∑ p : Fin D.n × Fin D.n, y (D.e p.2) * bar E (y' (l.form (D.y p.1) (D.y p.2) • D.e p.1)) := by
      rw [l.hermitian y' y, D.form_eq l y' y, hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hmul, bar_bar, mul_comm]
    calc l.form y y' = w * l.form y y' + bar E w * l.form y y' := by
          rw [← add_mul, hw, one_mul]
      _ = w * (∑ p : Fin D.n × Fin D.n, y (l.form (D.y p.1) (D.y p.2) • D.e p.1) * bar E (y' (D.e p.2))) +
          bar E w * (∑ p : Fin D.n × Fin D.n, y (D.e p.2) * bar E (y' (l.form (D.y p.1) (D.y p.2) • D.e p.1))) := by
          rw [← h1, ← h2]
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [map_smul, smul_eq_mul, hmul]
          ring
  exact ⟨D.n, fun p => w • (l.form (D.y p.1) (D.y p.2) • D.e p.1), fun p => D.e p.2, hdec,
    key _ _ hdec⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
