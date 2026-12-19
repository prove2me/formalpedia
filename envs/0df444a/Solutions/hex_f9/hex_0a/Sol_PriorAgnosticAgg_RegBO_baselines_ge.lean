-- Prove2me | solution 1 for PriorAgnosticAgg.RegBO_baselines_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:31:10.987008+00:00
-- url     : https://prove2.me/submissions/2ddc7b54-1fa9-4c7f-99d1-a40a35bcb33e

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_9c.hex_54.Thm_PriorAgnosticAgg_binRegret_le_Reg_CI_BO
import Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le
import Theorems.hex_7e.hex_e6.Thm_PriorAgnosticAgg_binRegret_average_prior_known_ge
import Theorems.hex_fa.hex_76.Thm_PriorAgnosticAgg_binRegret_heuristic_prior_known_ge
import Theorems.hex_de.hex_1e.Thm_PriorAgnosticAgg_binRegret_kong_known_ge

universe u
namespace PriorAgnosticAgg

namespace BOBase

lemma Reg_mono (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop) (h : ∀ I, P I → Q I) :
    Reg.{u} f P ≤ Reg.{u} f Q := by
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : Q J) =>
    ((regret f J : ℝ) : EReal)) I (h I hI)

/-- a binary-signal structure with an uninformative expert 2 lies in the CI ∩ BO class -/
lemma via_inst (f : ℝ → ℝ → ℝ) (lam u' v : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1)
    (hu : u' ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (c : ℝ)
    (h : c ≤ binRegret f 0 1 lam u' v 1 1) :
    ((c : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hR := binRegret_le_Reg_CI_BO.{u} f 0 1 ⟨le_refl _, zero_le_one, le_refl _⟩
    lam u' v 1 1 hl hu hv h1 h1 (Or.inr rfl)
  exact le_trans (EReal.coe_le_coe_iff.2 h) (le_trans hR (Reg_mono _ _ _ fun I hI => ⟨hI.1, hI.2.1⟩))

lemma c_lt : (5 * Real.sqrt 5 - 11) / 8 < (2498 / 100000 : ℝ) := by
  have h5 : Real.sqrt 5 < 22361/10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end BOBase

theorem RegBO_baselines_ge :
    ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    ((2498 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    (∀ l : ℝ, l ≤ 1 → ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
    RegBO.{u} fPre < ((2498 / 100000 : ℝ) : EReal) := by
  refine ⟨?_, ?_, fun l hl => ?_, ?_⟩
  · exact BOBase.via_inst _ (22/25) 0 (953/1000) (by norm_num) (by norm_num) (by norm_num) _
      binRegret_average_prior_known_ge
  · exact BOBase.via_inst _ (443/500) 0 (239/250) (by norm_num) (by norm_num) (by norm_num) _
      binRegret_heuristic_prior_known_ge
  · exact BOBase.via_inst _ (22/25) 0 (953/1000) (by norm_num) (by norm_num) (by norm_num) _
      (binRegret_kong_known_ge l hl)
  · exact lt_of_le_of_lt RegBO_fPre_le (EReal.coe_lt_coe_iff.2 BOBase.c_lt)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    ((2498 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    (∀ l : ℝ, l ≤ 1 → ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
    RegBO.{u} fPre < ((2498 / 100000 : ℝ) : EReal) :=
  PriorAgnosticAgg.RegBO_baselines_ge
