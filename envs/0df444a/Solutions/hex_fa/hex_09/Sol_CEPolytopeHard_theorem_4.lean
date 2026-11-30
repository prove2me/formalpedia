-- Prove2me | solution 1 for CEPolytopeHard.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:34.080382+00:00
-- url     : https://prove2.me/submissions/18e4d4db-cc0e-412f-9991-4ca9ab0e0d9a

import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_9c.hex_e6.Thm_CEPolytopeHard_rubinstein_gcircuit_hard
import Theorems.hex_2d.hex_f8.Thm_CEPolytopeHard_Red_core_exp
import Theorems.hex_ee.hex_d3.Thm_CEPolytopeHard_Red_core_poly
import Definitions.hex_80.hex_ab.Def_CEPolytopeHard_Assumption_2_2
open CEPolytopeHard
theorem gc_mono (τ τ' γ γ' : ℝ) (hτ : τ' ≤ τ) (hγ : γ' ≤ γ) (S : TetrisHard.Rows.SearchProblem)
    (h : CardinalMatching.SearchReduces (gcircuitProblem τ' γ') S) :
    CardinalMatching.SearchReduces (gcircuitProblem τ γ) S := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  refine ⟨f, g, hf, hg, fun s hs => ?_⟩
  obtain ⟨hv, ha⟩ := hfg s hs
  refine ⟨hv, fun t ht => ?_⟩
  obtain ⟨C, hC, hwf, hfo, v, hv1, hv2, hv3, hv4⟩ := ha t ht
  refine ⟨C, hC, hwf, hfo, v, hv1, hv2, hv3, ?_⟩
  have hsub : {i : Fin C.d | GateSat τ' C (fun j => ((v.getD j.val 0 : ℚ) : ℝ)) i} ⊆
      {i : Fin C.d | GateSat τ C (fun j => ((v.getD j.val 0 : ℚ) : ℝ)) i} := by
    intro i hi
    simp only [Set.mem_setOf_eq] at hi ⊢
    unfold GateSat at hi ⊢
    cases hg : C.gates.get i <;> simp only [hg] at hi ⊢
    all_goals first
      | linarith
      | (obtain ⟨h1, h2⟩ := hi
         exact ⟨fun h => by have := h1 (by linarith); linarith,
           fun h => by have := h2 (by linarith); linarith⟩)
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have : (1 - γ) * (C.d : ℝ) ≤ (1 - γ') * (C.d : ℝ) := by
    have : (0 : ℝ) ≤ C.d := by positivity
    nlinarith
  calc (1 - γ) * (C.d : ℝ) ≤ (1 - γ') * (C.d : ℝ) := this
    _ ≤ _ := hv4
    _ ≤ _ := by exact_mod_cast hcard
theorem exists_rat_between_pos (x : ℝ) (hx : 0 < x) : ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ x := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
  exact ⟨q, by exact_mod_cast hq1, hq2.le⟩
theorem solution :
    (∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ k : ℕ,
      PPADHard (ceProblem n₀ C (fun N => ((2 : ℝ) ^ (N ^ k + k))⁻¹))) ∧
    (Assumption_2_2 → ∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧
      PPADHard (ceProblem n₀ C (fun N => (N : ℝ) ^ (-c)))) := by
  constructor
  · obtain ⟨τ, hτ0, hτ1, hhard⟩ := rubinstein_gcircuit_hard
    obtain ⟨τ₀, hτ₀, hτ₀τ⟩ := exists_rat_between_pos τ hτ0
    have hτ₀1 : τ₀ < 1 / 4 := by
      have : (τ₀ : ℝ) < ((1 / 4 : ℚ) : ℝ) := by push_cast; exact lt_of_le_of_lt hτ₀τ hτ1
      exact_mod_cast this
    obtain ⟨n₀, hn₀⟩ := CEPolytopeHard.Red.core_exp τ₀ hτ₀ hτ₀1
    refine ⟨n₀, fun C hC => ?_⟩
    obtain ⟨k, hk⟩ := hn₀ C hC
    refine ⟨k, fun Q hQ => ?_⟩
    exact ConstrSOSP.searchReduces_trans _ _ _ (hhard Q hQ)
      (gc_mono τ τ₀ 0 0 hτ₀τ le_rfl _ hk)
  · rintro ⟨τ, γ, hτ0, hτ1, hγ0, hγ1, hhard⟩
    obtain ⟨τ₀, hτ₀, hτ₀τ⟩ := exists_rat_between_pos τ hτ0
    obtain ⟨γ₀, hγ₀, hγ₀γ⟩ := exists_rat_between_pos γ hγ0
    have hτ₀1 : τ₀ < 1 / 4 := by
      have : (τ₀ : ℝ) < ((1 / 4 : ℚ) : ℝ) := by push_cast; exact lt_of_le_of_lt hτ₀τ hτ1
      exact_mod_cast this
    have hγ₀1 : γ₀ < 1 := by
      have : (γ₀ : ℝ) < ((1 : ℚ) : ℝ) := by push_cast; exact lt_of_le_of_lt hγ₀γ hγ1
      exact_mod_cast this
    obtain ⟨n₀, hn₀⟩ := CEPolytopeHard.Red.core_poly τ₀ γ₀ hτ₀ hτ₀1 hγ₀ hγ₀1
    refine ⟨n₀, fun C hC => ?_⟩
    obtain ⟨c, hc, hk⟩ := hn₀ C hC
    refine ⟨c, hc, fun Q hQ => ?_⟩
    exact ConstrSOSP.searchReduces_trans _ _ _ (hhard Q hQ)
      (gc_mono τ τ₀ γ γ₀ hτ₀τ hγ₀γ _ hk)
