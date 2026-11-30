-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.sheetCover_squareLocal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:19:35.399791+00:00
-- url     : https://prove2.me/submissions/6f91ce2d-909e-4261-a06d-34f7c56ea607

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover

open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace T48Lift

theorem card_filter_le_Icc (K m : ℕ) (hm : m ≤ K) :
    ((Finset.Icc 1 K).filter (fun t => t ≤ m)).card = m := by
  have : (Finset.Icc 1 K).filter (fun t => t ≤ m) = Finset.Icc 1 m := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this]; simp

end T48Lift

open T48Lift in
theorem solution {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Analysis V) (E : Analysis W) (hvalid : ValidAnalysis D)
    (hAO : ∀ v, v ∈ D.A ∪ D.O)
    (p : W → V) (M : ℕ) (hcover : SheetCover D E p M) (s : ℕ) (hlocal : SquareLocal D s) :
    SquareLocal E s := by
  obtain ⟨-, -, hw, hA, hO, hbij⟩ := hcover
  intro X hX hind hcard
  have hXO : ∀ x ∈ X, p x ∈ D.O ∧ p x ∉ D.A := by
    intro x hx
    have hxA : x ∉ E.A := (Finset.mem_sdiff.1 (hX hx)).2
    have hpA : p x ∉ D.A := fun h => hxA ((hA x).2 h)
    rcases Finset.mem_union.1 (hAO (p x)) with h | h
    · exact absurd h hpA
    · exact ⟨h, hpA⟩
  set Y := X.image p with hY
  set m : V → ℕ := fun o => (X.filter (fun x => p x = o)).card with hm
  set K := X.card with hK
  have hmK : ∀ o, m o ≤ K := fun o => Finset.card_filter_le _ _
  let Yt : ℕ → Finset V := fun t => Y.filter (fun o => t ≤ m o)
  have hYtO : ∀ t, ∀ o ∈ Yt t, o ∈ D.O ∧ o ∉ D.A := by
    intro t o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ho).1
    exact hXO x hx
  -- (1) the square mass of X is the layer-cake sum
  have hsqX : squareMass E X = ∑ t ∈ Finset.Icc 1 K, squareMass D (Yt t) := by
    have h1 : squareMass E X = ∑ o ∈ Y, (m o : ℝ) * D.w o ^ 2 := by
      unfold squareMass
      simp_rw [hw]
      rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Y)
        (fun x hx => Finset.mem_image_of_mem p hx)]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    unfold squareMass
    simp only [Yt, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_le_Icc K (m o) (hmK o)]
  -- (2) local optimality on each layer
  have hlayer : ∀ t, squareMass D (Yt t) ≤ squareMass D (neighbors D (Yt t) D.A) := by
    intro t
    apply hlocal
    · intro o ho; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (hYtO t o ho).2⟩
    · intro u hu v hv huv
      exact hvalid.2.2.1 u (hYtO t u hu).1 v (hYtO t v hv).1 huv
    · calc (Yt t).card ≤ Y.card := Finset.card_filter_le _ _
        _ ≤ X.card := Finset.card_image_le
        _ ≤ 3 * s := hcard
  -- (3) the neighborhoods
  set NX := neighbors E X E.A with hNX
  set n : V → ℕ := fun a => (NX.filter (fun y => p y = a)).card with hn
  have hcount : ∀ a ∈ D.A, ∀ o ∈ Y, D.graph.Adj o a → m o ≤ n a := by
    intro a ha o ho hadj
    have hsurj : ∀ x ∈ X.filter (fun x => p x = o), ∃ y, E.graph.Adj x y ∧ p y = a := by
      intro x hx
      have hpx := (Finset.mem_filter.1 hx).2
      obtain ⟨y, hy, hpy⟩ := (hbij x).surjOn (show a ∈ {v | D.graph.Adj (p x) v} by
        simp only [Set.mem_ofPred_eq]; rw [hpx]; exact hadj)
      exact ⟨y, hy, hpy⟩
    choose! f hf using hsurj
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx x' hx' hxx => ?_)
    · obtain ⟨hadjf, hpf⟩ := hf x (Finset.mem_coe.1 hx)
      have hxX := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, hpf⟩
      rw [hNX]; simp only [neighbors, Finset.mem_filter]
      exact ⟨(hA _).2 (hpf ▸ ha), Or.inr ⟨x, hxX, hadjf⟩⟩
    · obtain ⟨h1, -⟩ := hf x (Finset.mem_coe.1 hx)
      obtain ⟨h2, -⟩ := hf x' (Finset.mem_coe.1 hx')
      have hp1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have hp2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
      rw [hxx] at h1
      exact (hbij (f x')).injOn (show x ∈ {z | E.graph.Adj (f x') z} from h1.symm)
        (show x' ∈ {z | E.graph.Adj (f x') z} from h2.symm) (by rw [hp1, hp2])
  have hsqN : squareMass E NX = ∑ a ∈ D.A, (n a : ℝ) * D.w a ^ 2 := by
    unfold squareMass
    simp_rw [hw]
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := D.A) (fun y hy => by
      rw [hNX] at hy; exact (hA y).1 (Finset.mem_filter.1 hy).1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hsqNt : ∑ t ∈ Finset.Icc 1 K, squareMass D (neighbors D (Yt t) D.A) ≤ squareMass E NX := by
    rw [hsqN]
    unfold squareMass neighbors
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    norm_cast
    -- the set of layers whose neighborhood contains `a` lies in `[1, n a]`
    refine le_trans (Finset.card_le_card (t := Finset.Icc 1 (n a)) fun t ht => ?_) (by simp)
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨ht1, -⟩, h⟩ := ht
    rw [Finset.mem_Icc]
    refine ⟨ht1, ?_⟩
    rcases h with h | ⟨o, ho, hadj⟩
    · exact absurd ha (hYtO t a h).2
    · have hoY := (Finset.mem_filter.1 ho).1
      exact le_trans (Finset.mem_filter.1 ho).2 (hcount a ha o hoY hadj)
  calc squareMass E X = ∑ t ∈ Finset.Icc 1 K, squareMass D (Yt t) := hsqX
    _ ≤ ∑ t ∈ Finset.Icc 1 K, squareMass D (neighbors D (Yt t) D.A) :=
        Finset.sum_le_sum fun t _ => hlayer t
    _ ≤ squareMass E NX := hsqNt
