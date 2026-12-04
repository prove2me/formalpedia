-- Prove2me | solution 1 for RhoArbitrage.theorem_3_15
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:26:45.524205+00:00
-- url     : https://prove2.me/submissions/366dc19f-7e53-4e12-a5e7-6a7ce0066118

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_8d.hex_0e.Def_RhoArbitrage_HasFatouOn
import Definitions.hex_f8.hex_9e.Def_RhoArbitrage_SensitiveToLargeExpectedLossesOn
import Definitions.hex_99.hex_65.Def_RhoArbitrage_rhoInf
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market
import Definitions.hex_12.hex_51.Def_RhoArbitrage_Market_rhoNu
import Definitions.hex_e3.hex_da.Def_RhoArbitrage_Market_AdmitsArbitrage
import Theorems.hex_e0.hex_e8.Thm_RhoArbitrage_display_2_1
import Theorems.hex_29.hex_51.Thm_RhoArbitrage_rhoInf_fatou_sensitivity
import Theorems.hex_5a.hex_94.Thm_RhoArbitrage_theorem_3_8
import Theorems.hex_7a.hex_87.Thm_RhoArbitrage_proposition_3_9
import Theorems.hex_48.hex_6a.Thm_RhoArbitrage_proposition_3_10

open MeasureTheory Filter RhoArbitrage

private lemma const_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (c : ℝ) : (fun _ : Ω => c) ∈ L :=
  hL.bounded_mem (fun _ => c) aestronglyMeasurable_const ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

private lemma R_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : M.R i ∈ L := by
  have h1 : M.R i = (M.S0 i)⁻¹ • (M.S1 i + (fun _ => -M.S0 i)) := by
    ext ω; simp [Market.R, sub_eq_add_neg, div_eq_inv_mul]
  rw [h1]
  exact hL.smul_mem _ _ (hL.add_mem _ (hM.S1_mem i) _ (const_mem_L hL (-M.S0 i)))

private lemma R_sub_r_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : (fun ω => M.R i ω - M.r) ∈ L := by
  have h1 : (fun ω => M.R i ω - M.r) = M.R i + (fun _ => -M.r) := by
    ext ω; simp [sub_eq_add_neg]
  rw [h1]
  exact hL.add_mem _ (R_mem_L hL hM i) _ (const_mem_L hL (-M.r))

private lemma finset_sum_mem_L {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) : (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => convert hL.zero_mem; simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + (fun ω => ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    exact hL.add_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma X_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) : M.X π ∈ L := by
  have h1 : M.X π = fun ω => ∑ i : Fin M.d, (π i • (fun ω => M.R i ω - M.r)) ω := by
    ext ω; simp [Market.X]
  rw [h1]
  exact finset_sum_mem_L hL Finset.univ _ fun i _ => hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i)

private lemma X_smul {Ω : Type*} (M : Market Ω) (t : ℝ) (π : Fin M.d → ℝ) :
    M.X (t • π) = t • M.X π := by
  ext ω; simp [Market.X, Finset.mul_sum, mul_assoc]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ)
    (hS : SensitiveToLargeExpectedLossesOn P M.excessSpace ρ) :
    List.TFAE [0 < M.rhoNu P (rhoInf ρ) 1, ¬ M.AdmitsArbitrage P (rhoInf ρ),
      ¬ M.AdmitsArbitrage P ρ] := by
  have h21 := display_2_1 P L hL ρ hρ
  have hFS_inf := rhoInf_fatou_sensitivity P L hL ρ hρ M hM hF hS
  have h39 := proposition_3_9 P L hL ρ hρ M hM
  have h310 := proposition_3_10 P L hL ρ hρ M hM hF hS
  tfae_have 3 → 2 := by
    intro hno harb
    apply hno
    rcases harb with ⟨πs, hmono, htend, hle⟩
    exact ⟨πs, hmono, htend, fun n =>
      le_trans (h21.2.2.2.1 (M.X (πs n)) (X_mem_L hL hM (πs n))) (hle n)⟩
  tfae_have 2 → 1 := by
    intro hno
    by_contra hle0
    push Not at hle0
    have hfin : M.rhoNu P (rhoInf ρ) 1 < ⊤ := lt_of_le_of_lt hle0 EReal.zero_lt_top
    rcases (theorem_3_8 P L hL (rhoInf ρ) h21.2.1 M hM hFS_inf.1 hFS_inf.2 1 zero_le_one hfin).1 with
      ⟨π, hπ_Pi, _, hπ_min⟩
    have hπ_val : rhoInf ρ (M.X π) ≤ 0 := by
      have heq : M.rhoNu P (rhoInf ρ) 1 = rhoInf ρ (M.X π) :=
        le_antisymm (sInf_le ⟨π, hπ_Pi, rfl⟩) (le_sInf fun _ ⟨π', hπ', h⟩ => h ▸ hπ_min π' hπ')
      exact heq ▸ hle0
    apply hno
    let πs : ℕ → Fin M.d → ℝ := fun n => ((n : ℝ) + 1) • π
    have hint_eq : ∀ n, ∫ ω, M.X (πs n) ω ∂P = (n : ℝ) + 1 := fun n => by
      have h1 : ∫ ω, M.X (πs n) ω ∂P = ((n : ℝ) + 1) * ∫ ω, M.X π ω ∂P := by
        simpa [πs, X_smul] using integral_const_mul ((n : ℝ) + 1) (M.X π)
      have h2 : ∫ ω, M.X π ω ∂P = 1 := hπ_Pi
      rw [h1, h2, mul_one]
    refine ⟨πs, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only
      rw [hint_eq a, hint_eq b]
      exact_mod_cast Nat.add_le_add_right hab 1
    · simp_rw [hint_eq]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    · intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hhom := h21.2.2.1 (M.X π) (X_mem_L hL hM π) ((n : ℝ) + 1) hn_pos
      rw [← X_smul] at hhom
      rw [show M.X (πs n) = M.X (((n : ℝ) + 1) • π) from rfl, hhom]
      calc
        (((n : ℝ) + 1 : ℝ) : EReal) * rhoInf ρ (M.X π)
            ≤ (((n : ℝ) + 1 : ℝ) : EReal) * 0 :=
              mul_le_mul_of_nonneg_left hπ_val (EReal.coe_nonneg.mpr hn_pos.le)
        _ = 0 := mul_zero _
  tfae_have 1 → 3 := by
    intro hpos harb
    have hnuP_lt : M.nuPlus P ρ < ⊤ := h310.2.2.2.1.mp hpos
    have hne : (ENNReal.ofReal '' {ν : ℝ | 0 ≤ ν ∧ 0 < M.rhoNu P ρ ν}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : M.nuPlus P ρ = ⊤ := by unfold Market.nuPlus; rw [hempty, sInf_empty]
      exact not_lt_of_ge (le_of_eq htop.symm) hnuP_lt
    rcases hne with ⟨_, ⟨ν₀, ⟨hν₀0, hν₀pos⟩, rfl⟩⟩
    have hν₀_pos : 0 < ν₀ := by
      rcases eq_or_lt_of_le hν₀0 with rfl | h
      · exact absurd hν₀pos (not_lt_of_ge h39.2.1)
      · exact h
    rcases harb with ⟨πs, _, htend, hle⟩
    rcases (tendsto_atTop.mp htend ν₀).exists with ⟨n, hn⟩
    let ν : ℝ := ∫ ω, M.X (πs n) ω ∂P
    have hlam1 : 1 ≤ ν / ν₀ := (one_le_div hν₀_pos).mpr hn
    have hlam_pos : 0 < ν / ν₀ := lt_of_lt_of_le zero_lt_one hlam1
    have hst := h39.1 ν₀ hν₀0 (ν / ν₀) hlam1
    rw [div_mul_cancel₀ ν hν₀_pos.ne'] at hst
    have hprod_pos : 0 < ((ν / ν₀ : ℝ) : EReal) * M.rhoNu P ρ ν₀ := by
      cases hv : M.rhoNu P ρ ν₀ using EReal.rec with
      | bot => rw [hv] at hν₀pos; exact absurd hν₀pos (not_lt_of_ge bot_le)
      | top => rw [EReal.coe_mul_top_of_pos hlam_pos]; exact EReal.zero_lt_top
      | coe r =>
        rw [hv] at hν₀pos
        have hr : 0 < r := by exact_mod_cast hν₀pos
        rw [← EReal.coe_mul]
        exact EReal.coe_pos.mpr (mul_pos hlam_pos hr)
    have hle_ρ : M.rhoNu P ρ ν ≤ ρ (M.X (πs n)) := sInf_le ⟨πs n, rfl, rfl⟩
    exact not_lt_of_ge (hle n) (lt_of_lt_of_le hprod_pos (le_trans hst hle_ρ))
  tfae_finish
