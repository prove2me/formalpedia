-- Prove2me | solution 1 for AutobidInapprox.conservative_ext_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:47.807718+00:00
-- url     : https://prove2.me/submissions/cf183359-4102-4161-900a-602729a16861

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem cea_sum_emb {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (f : β → ℝ)
    (hf : ∀ b, b ∉ Set.range e → f b = 0) : ∑ b, f b = ∑ a, f (e a) := by
  rw [← Finset.sum_map Finset.univ e f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hf
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_map_of_mem e (Finset.mem_univ a))

theorem solution {N S N' S' : Type} [Fintype N] [Fintype S] [Fintype N']
    [Fintype S'] (I : Instance N S) (I' : Instance N' S') (eN : N ↪ N') (eS : S ↪ S') (β : ℝ)
    (m : N' → ℝ) (x : N' → S' → ℝ)
    (hval : ∀ i j, I'.val (eN i) (eS j) = I.val i j) (hM : I'.M = I.M)
    (hho : ∀ i j, I'.highestOther m (eN i) (eS j) = I.highestOther (fun i' => m (eN i')) i j)
    (hold : ∀ i j', j' ∉ Set.range eS → x (eN i) j' = 0)
    (hnew : ∀ i' j, i' ∉ Set.range eN → x i' (eS j) = 0)
    (h : I'.IsApproxEquilibrium β m x) :
    I.IsApproxEquilibrium β (fun i => m (eN i)) (fun i j => x (eN i) (eS j)) := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hbid : ∀ i j, I'.bid m (eN i) (eS j) = I.bid (fun i' => m (eN i')) i j := by
    intro i j; simp [Instance.bid, hval]
  -- sums over S' restrict to S for an original autobidder
  have hS : ∀ i (g : S' → ℝ), ∑ j', x (eN i) j' * g j' = ∑ j, x (eN i) (eS j) * g (eS j) := by
    intro i g
    exact cea_sum_emb eS (fun j' => x (eN i) j' * g j') (fun j' hj' => by rw [hold i j' hj', zero_mul])
  have hV : ∀ i, ∑ j', x (eN i) j' * I'.val (eN i) j' = ∑ j, x (eN i) (eS j) * I.val i j := by
    intro i; rw [hS i]; simp only [hval]
  have hH : ∀ i, ∑ j', x (eN i) j' * I'.highestOther m (eN i) j' =
      ∑ j, x (eN i) (eS j) * I.highestOther (fun i' => m (eN i')) i j := by
    intro i; rw [hS i]; simp only [hho]
  refine ⟨fun i => by rw [← hM]; exact hm (eN i), fun i j => hx (eN i) (eS j), ?_, ?_, ?_, ?_⟩
  · intro i j hpos i'
    have := htop (eN i) (eS j) hpos (eN i')
    rwa [hbid, hbid] at this
  · intro j
    have := hsum (eS j)
    rw [cea_sum_emb eN (fun i' => x i' (eS j)) (fun i' hi' => hnew i' j hi')] at this
    exact this
  · intro i
    have := hros (eN i)
    rwa [hV, hH] at this
  · intro i hi
    have := hpace (eN i) (by rw [hM]; exact hi)
    rwa [hV, hH] at this
