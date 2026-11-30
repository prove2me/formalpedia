-- Prove2me | solution 1 for WilliamsonShmoys.single_edge_drawable__p2m_17bd3fa2_c9c6_4c63_b04a_aaecb94be96d_a2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:07.770595+00:00
-- url     : https://prove2.me/submissions/db18f99b-bb7c-4057-85b5-5af0f0efade9

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Tactic


set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution :
    ∀ i j : Fin 5, i ≠ j →
      ∃ L : SimpleGraph (Fin 5),
        WilliamsonShmoys.HasPlanarDrawingOn L ∧
        ∀ u v : Fin 5, L.Adj u v ↔
          (u = i ∧ v = j) ∨ (u = j ∧ v = i)  := by
  intro i j hij
  refine ⟨SimpleGraph.fromEdgeSet {s(i, j)}, ?_, fun u v => ?_⟩
  swap
  · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hij, hij.symm]
  let p : Fin 5 → ℝ × ℝ := fun k => ((k.val : ℝ), (k.val : ℝ)^2)
  have hp : Function.Injective p := fun a b h => by
    have := congrArg Prod.fst h
    simp only [p] at this
    exact Fin.val_injective (by exact_mod_cast this)
  have chord : ∀ a b : Fin 5, a ≠ b → ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ w, (1-t) • p a + t • p b ≠ p w := by
    intro a b hab t ht w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [p] at h1 h2
    have hne : ((a.val:ℝ) - b.val) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast fun e => hab (Fin.val_injective e)
    have : t * (1-t) * ((a.val:ℝ) - b.val)^2 = 0 := by
      rw [← h1] at h2; linear_combination h2
    have hpos : 0 < t * (1-t) * ((a.val:ℝ) - b.val)^2 :=
      mul_pos (mul_pos ht.1 (by linarith [ht.2])) (by positivity)
    exact hpos.ne' this
  refine ⟨p, fun a b t => (1-t) • p a + t • p b, hp, ?_, ?_⟩
  · intro a b hab _
    refine ⟨(by fun_prop : Continuous _).continuousOn, ?_, by simp, by simp, fun t ht w => chord a b hab.ne t ht w⟩
    intro s _ t _ h
    have h1 := congrArg Prod.fst h
    simp [p] at h1
    have hne : ((b.val:ℝ) - a.val) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast fun e => hab.ne' (Fin.val_injective e)
    have : (s - t) * ((b.val:ℝ) - a.val) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  · intro a b x y hab hxy h1 h2 hne
    exfalso
    apply hne
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h1 h2
    have := h1.1.trans h2.1.symm
    rcases Sym2.eq_iff.1 this with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2] at hab; exact absurd hxy (lt_asymm hab)

