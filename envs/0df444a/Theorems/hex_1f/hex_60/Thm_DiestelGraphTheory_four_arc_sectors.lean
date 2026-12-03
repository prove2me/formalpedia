-- Prove2me | Theorems.hex_1f.hex_60.Thm_DiestelGraphTheory_four_arc_sectors
-- name    : DiestelGraphTheory.four_arc_sectors
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:25:51.688102+00:00
-- url     : https://prove2.me/theorems/1f609111-fc44-53e5-ae8f-6da7077ffaf9
-- title:
--   Four polygonal arcs have alternating local sectors
-- statement:
--   Four polygonal arcs meeting only at their common starting point have a fixed alternating order. Arbitrarily small balls cut by the first and third arcs have two open preconnected sectors that meet the second and fourth arcs respectively.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), Proposition 5.1.2, first proof, local cyclic order and the Jordan curve separation of alternating Kempe chains. https://diestel-graph-theory.com/basic.html

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

namespace DiestelGraphTheory

theorem four_arc_sectors (o : ℝ × ℝ) (x : Fin 4 → ℝ × ℝ) (e : Fin 4 → Set (ℝ × ℝ))
    (hArc : ∀ i, IsArcBetween (e i) o (x i))
    (hMeet : ∀ i j, i ≠ j → e i ∩ e j ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r < δ ∧
        ∃ U W : Set (ℝ × ℝ), IsOpen U ∧ IsOpen W ∧ IsPreconnected U ∧ IsPreconnected W ∧
          Disjoint U W ∧ U ∪ W = Metric.ball o r \ (e (σ 0) ∪ e (σ 2)) ∧
          (U ∩ e (σ 1)).Nonempty ∧ (W ∩ e (σ 3)).Nonempty := by sorry

end DiestelGraphTheory
