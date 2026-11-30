-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:47:24.344499+00:00
-- url     : https://prove2.me/submissions/c20ce5b3-d082-4781-80e3-2eadb7729c30

import Definitions.hex_77.hex_cf.Def_SignFreeOracle_Separation_Graph

set_option autoImplicit false

namespace SPECA24

open SignFreeOracle.Separation

theorem exists_order {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (hc : Degenerate G c) :
    ∀ S : Finset V, ∃ f : V → ℕ, Set.InjOn f S ∧ ∀ u ∈ S,
      (S.filter (fun v => G.Adj u v ∧ f u < f v)).card ≤ c := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨v, hvS, hv⟩ := hc S hne
    have hv' : (S.filter (fun u => G.Adj v u)).card ≤ c := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hv
      convert hv using 2
      ext u; simp
    obtain ⟨f, hinj, hf⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
    refine ⟨fun w => if w = v then 0 else f w + 1, ?_, ?_⟩
    · intro a ha b hb hab
      simp only at hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · rw [hav, hbv]
      · rw [if_pos hav, if_neg hbv] at hab; omega
      · rw [if_neg hav, if_pos hbv] at hab; omega
      · rw [if_neg hav, if_neg hbv] at hab
        exact hinj (Finset.mem_erase.2 ⟨hav, ha⟩) (Finset.mem_erase.2 ⟨hbv, hb⟩) (by omega)
    · intro u hu
      by_cases huv : u = v
      · subst huv
        refine le_trans (Finset.card_le_card ?_) hv'
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.1⟩
      · refine le_trans (Finset.card_le_card ?_) (hf u (Finset.mem_erase.2 ⟨huv, hu⟩))
        intro w hw
        simp only [Finset.mem_filter, if_neg huv] at hw
        have hwv : w ≠ v := by
          rintro rfl; simp at hw
        simp only [if_neg hwv] at hw
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨⟨hwv, hw.1⟩, hw.2.1, by omega⟩

theorem card_adj_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : maxDegree G ≤ d) (v : V) : (Finset.univ.filter (fun u => G.Adj v u)).card ≤ d := by
  have h1 : Nat.card {u : V // G.Adj v u} ≤ maxDegree G := by
    unfold maxDegree
    exact le_ciSup (f := fun v => Nat.card {u : V // G.Adj v u}) (Set.finite_range _).bddAbove v
  have h2 : Nat.card {u : V // G.Adj v u} = (Finset.univ.filter (fun u => G.Adj v u)).card := by
    rw [Nat.card_eq_fintype_card (α := {u : V // G.Adj v u}), Fintype.card_subtype]
  rw [← h2]
  exact h1.trans hd

theorem bilinear {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c d : ℕ)
    (hc : Degenerate G c) (hd : maxDegree G ≤ d) (x y : V → ℝ) :
    ∑ v, ∑ u, (if G.Adj v u then y v * x u else 0) ≤
      2 * Real.sqrt ((c : ℝ) * d) * Real.sqrt (∑ v, y v ^ 2) * Real.sqrt (∑ u, x u ^ 2) := by
  classical
  obtain ⟨f, hinj, hf⟩ := exists_order G c hc Finset.univ
  set o : V → V → Prop := fun v u => G.Adj v u ∧ f v < f u with ho
  have hsplit : ∀ v u, (if G.Adj v u then y v * x u else 0) =
      (if o v u then y v * x u else 0) + (if o u v then y v * x u else 0) := by
    intro v u
    by_cases h : G.Adj v u
    · have hne : f v ≠ f u := fun e => G.ne_of_adj h (hinj (by simp) (by simp) e)
      rcases lt_or_gt_of_ne hne with hl | hl
      · simp [ho, h, hl, hl.not_gt, h.symm]
      · simp [ho, h, hl, hl.not_gt, h.symm]
    · have h' : ¬ G.Adj u v := fun e => h e.symm
      simp [ho, h, h']
  have hout : ∀ v, ∑ u, (if o v u then (1:ℝ) else 0) ≤ c := by
    intro v
    rw [Finset.sum_boole]
    exact_mod_cast hf v (by simp)
  have hin : ∀ v, ∑ u, (if o u v then (1:ℝ) else 0) ≤ d := by
    intro v
    rw [Finset.sum_boole]
    have := card_adj_le G d hd v
    have h2 : (Finset.univ.filter (fun u => o u v)).card ≤
        (Finset.univ.filter (fun u => G.Adj v u)).card := by
      apply Finset.card_le_card
      intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ho]
      exact fun h => h.1.symm
    exact_mod_cast h2.trans this
  -- generic Cauchy–Schwarz bound for an oriented relation with out-degree ≤ a, in-degree ≤ b
  have CS : ∀ (r : V → V → Prop) [DecidableRel r] (a b : ℝ),
      (∀ v, ∑ u, (if r v u then (1:ℝ) else 0) ≤ a) →
      (∀ u, ∑ v, (if r v u then (1:ℝ) else 0) ≤ b) →
      ∑ v, ∑ u, (if r v u then y v * x u else 0) ≤
        Real.sqrt (a * ∑ v, y v ^ 2) * Real.sqrt (b * ∑ u, x u ^ 2) := by
    intro r _ a b ha hb
    have e1 : ∑ v, ∑ u, (if r v u then y v * x u else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
          (if r p.1 p.2 then y p.1 else 0) * (if r p.1 p.2 then x p.2 else 0) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
      split_ifs <;> simp
    rw [e1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    gcongr
    · rw [Finset.sum_product]
      calc ∑ v, ∑ u, (if r v u then y v else 0) ^ 2
          = ∑ v, (∑ u, (if r v u then (1:ℝ) else 0)) * y v ^ 2 := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ v, a * y v ^ 2 := by
            gcongr with v
            exact ha v
        _ = a * ∑ v, y v ^ 2 := by rw [Finset.mul_sum]
    · rw [Finset.sum_product, Finset.sum_comm]
      calc ∑ u, ∑ v, (if r v u then x u else 0) ^ 2
          = ∑ u, (∑ v, (if r v u then (1:ℝ) else 0)) * x u ^ 2 := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ u, b * x u ^ 2 := by
            gcongr with u
            exact hb u
        _ = b * ∑ u, x u ^ 2 := by rw [Finset.mul_sum]
  have h1 := CS o c d hout hin
  have h2 := CS (fun v u => o u v) d c hin hout
  have hY : 0 ≤ ∑ v, y v ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX : 0 ≤ ∑ u, x u ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc0 : (0:ℝ) ≤ c := by positivity
  have hd0 : (0:ℝ) ≤ d := by positivity
  rw [Real.sqrt_mul hc0, Real.sqrt_mul hd0] at h1
  rw [Real.sqrt_mul hd0, Real.sqrt_mul hc0] at h2
  rw [Real.sqrt_mul hc0]
  calc ∑ v, ∑ u, (if G.Adj v u then y v * x u else 0)
      = ∑ v, ∑ u, (if o v u then y v * x u else 0) +
        ∑ v, ∑ u, (if o u v then y v * x u else 0) := by
        simp only [hsplit, Finset.sum_add_distrib]
    _ ≤ _ := by linarith [add_le_add h1 h2]

end SPECA24

open SignFreeOracle.Separation in
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (c d : ℕ)
    (hc : Degenerate G c) (hd : maxDegree G ≤ d) :
    adjNorm G ≤ 2 * Real.sqrt ((c : ℝ) * d) := by
  classical
  unfold adjNorm
  set K := 2 * Real.sqrt ((c : ℝ) * d) with hK
  have hK0 : 0 ≤ K := by positivity
  apply Real.sSup_le _ hK0
  rintro z ⟨x, hx, rfl⟩
  set g : V → ℝ := fun v => ∑ u, (if G.Adj v u then (1 : ℝ) else 0) * x u with hg
  rw [EuclideanSpace.norm_eq]
  rw [EuclideanSpace.norm_eq] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx ⊢
  change Real.sqrt (∑ i, g i ^ 2) ≤ K
  have hb := SPECA24.bilinear G c d hc hd (fun u => x.ofLp u) g
  rw [hx, mul_one] at hb
  have e : ∑ v, ∑ u, (if G.Adj v u then g v * x.ofLp u else 0) = ∑ v, g v ^ 2 := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    calc ∑ u, (if G.Adj v u then g v * x.ofLp u else 0)
        = g v * ∑ u, (if G.Adj v u then (1 : ℝ) else 0) * x.ofLp u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          split_ifs <;> simp
      _ = g v ^ 2 := by rw [sq]
  rw [e] at hb
  set N := Real.sqrt (∑ v, g v ^ 2)
  have hN : N ^ 2 = ∑ v, g v ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  rw [← hN] at hb
  nlinarith
