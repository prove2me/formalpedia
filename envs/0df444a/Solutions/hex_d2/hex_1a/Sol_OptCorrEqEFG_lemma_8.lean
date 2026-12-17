-- Prove2me | solution 1 for OptCorrEqEFG.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:15:39.764486+00:00
-- url     : https://prove2.me/submissions/da770b02-9071-45de-bf0c-e0bc87fb6247

import Theorems.hex_cb.hex_a6.Thm_OptCorrEqEFG_proposition_1

open OptCorrEqEFG OptCorrEqEFG.EFG

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (hfix : G.fMap τ = τ)
    (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) :
    G.delta τ i I a ≤ 0 := by
  classical
  let g := G.delta τ i I
  let s := ∑ b, max 0 (g b)
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => le_max_left ..
  have fixed (b) : τ i I b * s = max 0 (g b) := by
    have he : (τ i I b + max 0 (g b)) / (1 + s) = τ i I b :=
      congrArg (fun t : G.BProf => t i I b) hfix
    have := (div_eq_iff (by linarith : (1:ℝ) + s ≠ 0)).mp he
    linarith
  by_contra! ha
  change 0 < g a at ha
  have hsa : max 0 (g a) ≤ s :=
    Finset.single_le_sum (f := fun b => max 0 (g b)) (fun _ _ => le_max_left ..) (Finset.mem_univ a)
  have hsp : 0 < s := ha.trans_le ((le_max_right ..).trans hsa)
  have nn (b) : 0 ≤ τ i I b * g b := by
    by_cases hb : 0 ≤ g b
    · exact mul_nonneg ((hτ i I).1 b) hb
    · have hz := fixed b
      rw [max_eq_left (le_of_not_ge hb)] at hz
      have := (mul_eq_zero.mp hz).resolve_right hsp.ne'
      simp [this]
  have hpa : 0 < τ i I a := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hs
    rw [fixed, max_eq_right ha.le] at this
    linarith
  have hn := Finset.single_le_sum (f := fun b => τ i I b * g b)
    (fun b _ => nn b) (Finset.mem_univ a)
  exact (mul_pos hpa ha).not_ge (hn.trans_eq (proposition_1 G hG hPR τ hτ i I))
