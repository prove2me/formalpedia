-- Prove2me | solution 1 for ProperEqExtensive.Sec2.nash_not_perfectEq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:44.898702+00:00
-- url     : https://prove2.me/submissions/9a1553e5-cc34-4fc1-bace-ccc1b9c20478

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

/-- Identical-interest `2×2` game: both players get `1` at `(0,0)` and `0` otherwise. -/
def nnA : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]

noncomputable def nnG : NFGame (Fin 2) (fun _ => Fin 2) := ⟨fun _ s => nnA (s 0) (s 1)⟩

theorem nn_exp (π : ∀ _ : Fin 2, Fin 2 → ℝ) (i : Fin 2) :
    nnG.expUtil i π = ∑ a, ∑ b, π 0 a * π 1 b * nnA a b := by
  unfold NFGame.expUtil
  have h := (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2)
    (fun s => (∏ j, π j (s j)) * nnA (s 0) (s 1))
    (fun p => π 0 p.1 * π 1 p.2 * nnA p.1 p.2)
    (by intro s; simp [Fin.prod_univ_two])).trans (Fintype.sum_prod_type _)
  convert h using 2
  · congr 1; exact Subsingleton.elim _ _
  · rfl

theorem nn_dev0 (π : ∀ _ : Fin 2, Fin 2 → ℝ) (a : Fin 2) :
    nnG.devUtil 0 a π = π 1 0 * nnA a 0 + π 1 1 * nnA a 1 := by
  unfold NFGame.devUtil
  rw [nn_exp]
  simp [Function.update, pureMixed, Fin.sum_univ_two]

theorem nn_dev1 (π : ∀ _ : Fin 2, Fin 2 → ℝ) (b : Fin 2) :
    nnG.devUtil 1 b π = π 0 0 * nnA 0 b + π 0 1 * nnA 1 b := by
  unfold NFGame.devUtil
  rw [nn_exp]
  simp [Function.update, pureMixed, Fin.sum_univ_two]

theorem nash_not_perfectEq' :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 2)) (πs : ∀ _ : Fin 2, Fin 2 → ℝ),
      G.IsNash πs ∧ ¬ G.IsPerfectEq πs := by
  refine ⟨nnG, fun _ => ![0, 1], ⟨fun i => ⟨fun a => ?_, ?_⟩, fun i a => ?_⟩, ?_⟩
  · fin_cases a <;> simp
  · simp [Fin.sum_univ_two]
  · rw [nn_exp]
    fin_cases i <;> fin_cases a <;> simp [nn_dev0, nn_dev1, nnA, Fin.sum_univ_two]
  · rintro ⟨πt, εt, hpos, hε, hπ, hp⟩
    have h1 : Tendsto (fun t => πt t 0 1) atTop (𝓝 1) := by
      have := ((continuous_apply (1 : Fin 2)).tendsto _).comp
        (((continuous_apply (0 : Fin 2)).tendsto _).comp hπ)
      simpa [Function.comp_def] using this
    have e1 : ∀ᶠ t in atTop, εt t < 1 / 2 := hε.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ t in atTop, 1 / 2 < πt t 0 1 := h1.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨t, ht1, ht2⟩ := (e1.and e2).exists
    obtain ⟨⟨pp, ps⟩, o0⟩ := hp t 0
    obtain ⟨⟨qp, qs⟩, o1⟩ := hp t 1
    have q0 := qp 0
    -- strategy 1 is strictly worse than strategy 0 for player 0 against a fully mixed opponent
    have a1 : πt t 0 1 ≤ εt t := o0 1 0 (by simp [nn_dev0, nnA]; linarith)
    linarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 2)) (πs : ∀ _ : Fin 2, Fin 2 → ℝ),
      G.IsNash πs ∧ ¬ G.IsPerfectEq πs :=
  ProperEqExtensive.Sec2.nash_not_perfectEq'
