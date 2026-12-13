-- Prove2me | solution 1 for LongShortSI.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T21:32:26.764354+00:00
-- url     : https://prove2.me/submissions/40039af5-6775-4629-b3ce-8c0fb00e53e7

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_85.hex_a8.Thm_LongShortSI_ll_equilibrium
import Theorems.hex_c3.hex_e1.Thm_LongShortSI_ssi_threshold
import Theorems.hex_ee.hex_bb.Thm_LongShortSI_hhat_threshold
import Theorems.hex_44.hex_62.Thm_LongShortSI_reseller_large_d
import Theorems.hex_cc.hex_55.Thm_LongShortSI_proposition_1_i
import Theorems.hex_1b.hex_53.Thm_LongShortSI_proposition_1_ii

open scoped NNReal
open LongShortSI

private lemma outcome_eq_of_matchesSSNI_matchesLL {a d : ℝ} {o1 o2 : Outcome}
    (h1 : MatchesSSNI a d o1) (h2 : MatchesLL a d o2) : o1 = o2 := by
  cases o1
  cases o2
  unfold MatchesSSNI at h1
  unfold MatchesLL at h2
  dsimp only at h1 h2
  have hw1 : ∀ i, _ = _ := fun i => (h1.1 i).1.trans (h2.1 i).1.symm
  have hw2 : ∀ i, _ = _ := fun i => (h1.1 i).2.1.trans (h2.1 i).2.1.symm
  have hq1 : ∀ i, _ = _ := fun i => (h1.1 i).2.2.1.trans (h2.1 i).2.2.1.symm
  have hq2 : ∀ i, _ = _ := fun i => (h1.1 i).2.2.2.1.trans (h2.1 i).2.2.2.1.symm
  have hs1 : ∀ i, _ = _ := fun i => (h1.1 i).2.2.2.2.1.trans (h2.1 i).2.2.2.2.1.symm
  have hs2 : ∀ i, _ = _ := fun i => (h1.1 i).2.2.2.2.2.1.trans (h2.1 i).2.2.2.2.2.1.symm
  have hinv : ∀ i, _ = _ := fun i => (h1.1 i).2.2.2.2.2.2.2.1.trans (h2.1 i).2.2.2.2.2.2.2.1.symm
  have hsup : ∀ i, _ = _ := fun i => (h1.1 i).2.2.2.2.2.2.2.2.trans (h2.1 i).2.2.2.2.2.2.2.2.symm
  have hres : _ = _ := h1.2.trans h2.2.symm
  congr 1
  · exact funext hw1
  · exact funext hw2
  · exact funext hq1
  · exact funext hq2
  · exact funext hs1
  · exact funext hs2
  · exact funext hinv
  · exact funext hsup

theorem solution :
    ∃ d1 d2 : ℝ, 0 < d1 ∧ d1 < 1 ∧ 0 < d2 ∧ d2 < 1 ∧
    ∀ a d h : ℝ, 0 < a → 0 ≤ d → d < 1 → 0 ≤ h →
      (hhat a d ≤ hSSI a d ∧ (0 < d → hhat a d < hSSI a d)) ∧
      (h < hhat a d → ∀ (σ : SSProfile) (τ : LLProfile),
        SSIEq a d h σ → τ.IsSPE a d h →
        ∀ i, (τ.outcome a d h).supplier i < (σ.outcome a d h).supplier i) ∧
      (hhat a d < h → h < hSSI a d → ∀ (σ : SSProfile) (τ : LLProfile),
        SSIEq a d h σ → τ.IsSPE a d h →
        ∀ i, (σ.outcome a d h).supplier i < (τ.outcome a d h).supplier i) ∧
      (d1 < d → h < hSSI a d → ∀ (σ : SSProfile) (τ : LLProfile),
        SSIEq a d h σ → τ.IsSPE a d h →
        ∀ i, (σ.outcome a d h).supplier i < (τ.outcome a d h).supplier i) ∧
      (d2 < d → h < hSSI a d → ∀ (σ : SSProfile) (τ : LLProfile),
        SSIEq a d h σ → τ.IsSPE a d h →
        (τ.outcome a d h).reseller < (σ.outcome a d h).reseller) ∧
      (hSSI a d < h → ∀ σ : SSProfile, σ.IsSPE a d h →
        (∀ i, (σ.outcome a d h).inv i = 0) ∧
        ∀ τ : LLProfile, τ.IsSPE a d h → σ.outcome a d h = τ.outcome a d h) ∧
      (h < hSSI a d → ∃ σ : SSProfile, SSIEq a d h σ) ∧
      (∃ τ : LLProfile, τ.IsSPE a d h) ∧
      (hSSI a d < h → ∃ σ : SSProfile, σ.IsSPE a d h) := by
  rcases hhat_threshold with ⟨d1, hd1_pos, hd1_lt, hhhat⟩
  rcases reseller_large_d with ⟨d2, hd2_pos, hd2_lt, hres⟩
  refine ⟨d1, d2, hd1_pos, hd1_lt, hd2_pos, hd2_lt, fun a d h ha hd0 hd1 hh0 => ?_⟩
  have h1 := hhhat a ha
  have h1d := h1.1 d hd0 hd1
  have h2 := hres a ha
  have hll := ll_equilibrium a d h ha hd0 hd1 hh0
  have hp1ii := proposition_1_ii a d h ha hd0 hd1
  refine ⟨⟨h1d.2.2.1, h1d.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh_lt σ τ hσ hτ i
    have hh_ssi : h < hSSI a d := lt_of_lt_of_le hh_lt h1d.2.2.1
    have hssi := ((proposition_1_i a d h ha hd0 hd1 hh0 hh_ssi).2 σ hσ).1
    have hτo := hll.2 τ hτ
    rw [(hssi.1 i).2.2.2.2.2.2.2.2, (hτo.1 i).2.2.2.2]
    exact h1d.2.2.2.2.2.1 h hh_lt
  · intro hh_gt hh_ssi σ τ hσ hτ i
    have hssi := ((proposition_1_i a d h ha hd0 hd1 hh0 hh_ssi).2 σ hσ).1
    have hτo := hll.2 τ hτ
    rw [(hssi.1 i).2.2.2.2.2.2.2.2, (hτo.1 i).2.2.2.2]
    exact h1d.2.2.2.2.2.2 h hh_gt hh_ssi
  · intro hd_gt hh_ssi σ τ hσ hτ i
    have hssi := ((proposition_1_i a d h ha hd0 hd1 hh0 hh_ssi).2 σ hσ).1
    have hτo := hll.2 τ hτ
    rw [(hssi.1 i).2.2.2.2.2.2.2.2, (hτo.1 i).2.2.2.2]
    exact h1.2.2.2.2.2.2 d hd_gt hd1 h hh0 hh_ssi
  · intro hd_gt hh_ssi σ τ hσ hτ
    have hssi := ((proposition_1_i a d h ha hd0 hd1 hh0 hh_ssi).2 σ hσ).1
    have hτo := hll.2 τ hτ
    rw [hssi.2, hτo.2.1]
    exact h2.2.2 d hd_gt hd1 h hh0 hh_ssi
  · intro hh_gt σ hσ
    have hssni := (hp1ii.2 hh_gt σ hσ).2.2
    have hh_pos : 0 < h := by
      have hthr := ssi_threshold a d ha hd0 hd1
      have h1m : 0 < 1 - d := by linarith
      have h2m : 0 < 2 - d := by linarith
      have hni_pos : 0 < hSSNI a d := by unfold hSSNI; positivity
      linarith [hthr.2.2.2.2.2.2.2.2.2.1]
    refine ⟨fun i => (hssni.1 i).2.2.2.2.2.2.2.1, fun τ hτ => ?_⟩
    exact outcome_eq_of_matchesSSNI_matchesLL hssni ((hll.2 τ hτ).2.2 hh_pos)
  · intro hh_ssi
    exact (proposition_1_i a d h ha hd0 hd1 hh0 hh_ssi).1
  · rcases hll.1 with ⟨τ, hτ, _⟩
    exact ⟨τ, hτ⟩
  · intro hh_gt
    rcases hp1ii.1 hh_gt.le with ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩
