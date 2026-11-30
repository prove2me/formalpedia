-- Prove2me | solution 2 for RamanujanLiftTower136.Tower.mean_zero_spectral_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:56:40.237941+00:00
-- url     : https://prove2.me/submissions/ff4fd12e-f448-4978-b613-e913d8662506
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bf.hex_58.Thm_RamanujanLiftTower136_Tower_adjacency_is_hecke
import Theorems.hex_d0.hex_07.Thm_RamanujanLiftTower136_Tower_hecke_eigenvalue_ramanujan_bound
import Theorems.hex_c8.hex_49.Thm_RamanujanLiftTower136_Tower_norm_class_functions_constant
import Theorems.hex_c2.hex_26.Thm_RamanujanLiftTower136_Tower_level_order_is_eichler

open RamanujanLiftTower136.Tower in
theorem solution (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n)
    (lambda : ℂ) (h : Vertex n → ℂ) (hne : h ≠ 0)
    (hzero : ∑ t, h t = 0) (heigen : ∀ t, adjacency p n h t = lambda*h t) :
    ‖lambda‖ ≤ 2 * Real.sqrt p := by
  classical
  obtain ⟨hbij, -, hadj⟩ := adjacency_is_hecke p n hp hn
  -- transport the eigenfunction to ideal classes
  let H : IdealClass → ℂ := fun c =>
    if hc : ∃ t : Vertex n, vertexClass n t = c then h hc.choose else 0
  have hH : ∀ t, H (vertexClass n t) = h t := by
    intro t
    have hc : ∃ s : Vertex n, vertexClass n s = vertexClass n t := ⟨t, rfl⟩
    simp only [H, dif_pos hc]
    congr 1
    exact hbij.injOn (Set.mem_univ _) (Set.mem_univ _) hc.choose_spec
  have hcomp : (fun s => H (vertexClass n s)) = h := funext hH
  have heig' : ∀ c ∈ classSet (levelOrder n), hecke p (levelOrder n) H c = lambda * H c := by
    intro c hc
    obtain ⟨t, -, rfl⟩ := hbij.surjOn hc
    rw [← hadj H t, hcomp, heigen t, hH]
  rcases hecke_eigenvalue_ramanujan_bound p (n+2) hp (levelOrder n) (level_order_is_eichler n)
      lambda H heig' with h1 | h2
  · exact h1
  · exfalso
    apply hne
    have hconst : ∀ t, h t = h 0 := by
      intro t
      rw [← hH t, ← hH 0]
      exact norm_class_functions_constant n H h2 _ _ (hbij.mapsTo (Set.mem_univ t))
        (hbij.mapsTo (Set.mem_univ 0))
    have hsum : ∑ t : Vertex n, h t = (Fintype.card (Vertex n) : ℂ) * h 0 := by
      rw [Finset.sum_congr rfl (fun t _ => hconst t), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hzero] at hsum
    have hcard : (Fintype.card (Vertex n) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have h0 : h 0 = 0 := by
      rcases mul_eq_zero.1 hsum.symm with h3 | h3
      · exact absurd h3 hcard
      · exact h3
    funext t; rw [hconst t, h0]; rfl
