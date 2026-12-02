-- Prove2me | solution 1 for HighUncertHT.Game.ae_ctrlPath_mem_pathSpace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:58:45.785666+00:00
-- url     : https://prove2.me/submissions/0a2f3cbe-548a-4788-a3cc-8649c018f6de

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control

open MeasureTheory ProbabilityTheory HighUncertHT.Game

theorem solution {L : ℕ} (S : Setting L) (n : ℕ) (f : AdversaryControl S n) :
    ∀ᵐ ω ∂f.law, f.ctrlPath ω ∈ pathSpace S n := by
  have key : ∀ i : ℕ, ∀ ℓ : Fin L, f.law {ω | ω (i + 1) ℓ < 0} = 0 := by
    intro i ℓ
    have hmeas : MeasurableSet {p : ((j : Finset.Iic i) → (Fin L → ℝ)) × (Fin L → ℝ) | p.2 ℓ < 0} :=
      measurableSet_lt ((measurable_pi_apply ℓ).comp measurable_snd) measurable_const
    have hg : Measurable (fun x : ℕ → Fin L → ℝ => (Preorder.frestrictLe i x, x (i + 1))) := by
      fun_prop
    have h1 : f.law {ω | ω (i + 1) ℓ < 0} =
        (f.law.map (fun x => (Preorder.frestrictLe i x, x (i + 1))))
          {p : ((j : Finset.Iic i) → (Fin L → ℝ)) × (Fin L → ℝ) | p.2 ℓ < 0} := by
      rw [Measure.map_apply hg hmeas]; rfl
    rw [h1, AdversaryControl.law,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply hmeas]
    have hx : ∀ x, f.kernel i x (Prod.mk x ⁻¹'
        {p : ((j : Finset.Iic i) → (Fin L → ℝ)) × (Fin L → ℝ) | p.2 ℓ < 0}) = 0 := by
      intro x
      rw [f.kernel_eq]
      exact Measure.pi_eval_preimage_null _ (s := Set.Iio 0)
        (S.cls_support n ℓ _ (f.policy_mem i x ℓ))
    simp only [hx, lintegral_zero]
  have hnn : ∀ i : ℕ, ∀ ℓ : Fin L, ∀ᵐ ω ∂f.law, 0 ≤ ω (i + 1) ℓ := fun i ℓ => by
    rw [ae_iff]; simpa [not_le] using key i ℓ
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hnn i)] with ω hω
  intro i
  exact ⟨fun ℓ => f.policy_mem _ _ _, fun ℓ => hω i ℓ⟩
