-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectBR_subopt_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:38.614091+00:00
-- url     : https://prove2.me/submissions/68eb4074-3cf5-49ef-bf25-30138a1b380d

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_subopt_mass' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) :
    ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), π i a ≤
      ε * Fintype.card (S i) := by
  obtain ⟨⟨hpos, hsum⟩, hord⟩ := hπ
  have hle1 : ∀ b, π i b ≤ 1 := fun b => by
    rw [← hsum]; exact Finset.single_le_sum (fun c _ => (hpos c).le) (Finset.mem_univ b)
  have hterm : ∀ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π),
      π i a ≤ ε := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, b, hlt⟩ := ha
    exact hord a b hlt
  calc ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), π i a
      ≤ ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), ε :=
        Finset.sum_le_sum hterm
    _ = (Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π)).card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Finset.univ : Finset (S i)).card * ε := by
        gcongr
        exact Finset.filter_subset _ _
    _ = ε * Fintype.card (S i) := by rw [Finset.card_univ, mul_comm]

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) :
    ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), π i a ≤
      ε * Fintype.card (S i) :=
  ProperEqExtensive.Sec2.perfectBR_subopt_mass' G ε hε i π hπ
