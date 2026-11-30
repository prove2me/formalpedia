-- Prove2me | solution 1 for ARGFContract.Hardness.net_utility_eq_eps_h
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:05:58.77154+00:00
-- url     : https://prove2.me/submissions/a3577b40-0cdb-4461-8f05-93d596b69cf8

import Definitions.hex_90.hex_9c.Def_ARGFContract_Hardness_RankConstruction
namespace ARGFContract.Hardness

/-- Proof of Theorem 1, p. 9: costs are nonnegative and utility is epsilon h. -/


theorem _root_.solution {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (∀ i : Fin n, 0 ≤ rankCompetency i) ∧
    (∀ S, netUtility (graphGain G) rankCompetency S = epsilon n * independentGain G S) ∧
    maxSubset (fun S => netUtility (graphGain G) rankCompetency S) =
      epsilon n * ((G.indepNum : ℚ) / n) := by
  classical
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have he : 0 ≤ epsilon n := by unfold epsilon; positivity
  have hu (S : Finset (Fin n)) :
      netUtility (graphGain G) rankCompetency S = epsilon n * independentGain G S := by
    unfold netUtility graphGain
    ring
  refine ⟨?_, hu, ?_⟩
  · intro i
    have hi : (i.val : ℚ) ≤ (n : ℚ) := by exact_mod_cast i.isLt.le
    unfold rankCompetency
    exact div_nonneg (sub_nonneg.mpr hi) (by positivity)
  · unfold maxSubset
    apply le_antisymm
    · apply Finset.sup'_le
      intro S _
      rw [hu]
      apply mul_le_mul_of_nonneg_left _ he
      unfold independentGain
      split
      · next hs =>
          exact div_le_div_of_nonneg_right (by exact_mod_cast hs.card_le_indepNum) hnq.le
      · exact div_nonneg (by positivity) hnq.le
    · obtain ⟨S, hs⟩ := G.exists_isNIndepSet_indepNum
      have hi : G.IsIndepSet (S : Set (Fin n)) := hs.1
      have hc : S.card = G.indepNum := hs.2
      have hg : independentGain G S = (G.indepNum : ℚ) / n := by simp [independentGain, hi, hc]
      rw [← hg, ← hu]
      exact Finset.le_sup' _ (Finset.mem_univ S)


end ARGFContract.Hardness

