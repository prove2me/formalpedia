-- Prove2me | solution 1 for OptCorrEqEFG.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:12:44.747827+00:00
-- url     : https://prove2.me/submissions/bc51a70f-681c-4d7e-a9bb-cbee31be68be

import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game
import Theorems.hex_cb.hex_0e.Thm_FamousTheorems_caratheodory_convexity

open OptCorrEqEFG OptCorrEqEFG.EFG

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (_ : G.WellFormed)
    (_ : G.PerfectRecall) (μ : G.Prof → ℝ) (hμ : G.IsPlan μ) (H : Finset G.HTuple) :
    ∃ (S : Finset G.Prof) (μ' : G.Prof → ℝ), G.IsPlan μ' ∧
      S = Finset.univ.filter (fun σ => μ' σ ≠ 0) ∧ S.card ≤ H.card + 1 ∧
      ∀ h ∈ H, ∑ σ, μ σ * EFG.ind (G.ProfConsH σ h) = ∑ σ, μ' σ * EFG.ind (G.ProfConsH σ h) := by
  classical
  let v (σ : G.Prof) (h : H) := EFG.ind (G.ProfConsH σ h.val)
  let x := ∑ σ, μ σ • v σ
  have hx : x ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ..).sum_mem (fun σ _ => hμ.1 σ) hμ.2
      (fun σ _ => subset_convexHull ℝ _ (Set.mem_range_self σ))
  rw [FamousTheorems.caratheodory_convexity] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hi, hc⟩ := hx
  have bound : t.card ≤ H.card + 1 := by
    simpa [Module.finrank_pi] using hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨w, hw, hw1, he⟩ := (t.convexHull_eq (R := ℝ) ▸ hc)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at he
  have rep (j : t) : ∃ σ, v σ = j.val := ht j.property
  choose r hr using rep
  let ν (σ : G.Prof) := ∑ j : t, if r j = σ then w j.val else 0
  refine ⟨_, ν, ⟨fun σ => Finset.sum_nonneg (fun j _ => by split_ifs <;> simp_all), ?_⟩, rfl, ?_, ?_⟩
  · unfold ν
    rw [Finset.sum_comm]
    simpa [Finset.sum_attach] using hw1
  · refine le_trans (Finset.card_le_card (t := Finset.univ.image r) ?_) ((Finset.card_image_le.trans ?_) : _ ≤ H.card + 1)
    · intro σ hσ
      by_contra hn
      have hz : ∀ j, r j ≠ σ := by simpa using hn
      exact (Finset.mem_filter.mp hσ).2 (by simp [ν, hz])
    · simpa using bound
  · intro h hh
    let k : H := ⟨h, hh⟩
    change (∑ σ, μ σ * v σ k) = ∑ σ, ν σ * v σ k
    have eqx := congrFun he k
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq] at eqx
    rw [← eqx]
    unfold ν
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, hr]
    exact (Finset.sum_attach t (fun y => w y * y k)).symm
