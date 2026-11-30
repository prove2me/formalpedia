-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.dominated_point_tight_min_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:36.658049+00:00
-- url     : https://prove2.me/submissions/61cb239b-1ade-4405-819c-0952572b25e0

import Mathlib
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid
import Theorems.hex_58.hex_45.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (hxw : ∀ e, x e ≤ w e / lam)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) (hmin : ∑ e ∈ G.enteringArcs S, w e ≤ lam) :
    ∑ e ∈ G.enteringArcs S, x e = 1 ∧
      ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e = (S.card : ℝ) - 1 ∧
      ∀ e ∈ G.enteringArcs S, x e = w e / lam := by
  have hv := arborescence_polytope_valid G r x hx
  have h1 := hv.2.2.2.2 S hS
  have hup : ∑ e ∈ G.enteringArcs S, x e ≤ ∑ e ∈ G.enteringArcs S, w e / lam :=
    Finset.sum_le_sum (fun e _ => hxw e)
  have hw' : ∑ e ∈ G.enteringArcs S, w e / lam ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hlam]; exact hmin
  have heq : ∑ e ∈ G.enteringArcs S, x e = 1 := by linarith
  have hid := arborescence_polytope_count_identity G r S hS.2 x hx
  refine ⟨heq, by linarith, ?_⟩
  have hsum : ∑ e ∈ G.enteringArcs S, (w e / lam - x e) = 0 := by
    rw [Finset.sum_sub_distrib]
    have : ∑ e ∈ G.enteringArcs S, w e / lam = 1 := by linarith
    linarith
  intro e he
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => by linarith [hxw f])).1 hsum e he
  linarith
