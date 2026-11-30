-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.integral_flow_swap_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:43.33477+00:00
-- url     : https://prove2.me/submissions/fedbcada-8440-4823-97e5-b769c67e5299

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace IFS

variable {n m : ℕ}

lemma ite_inst {α : Type} {c : Prop} (i1 i2 : Decidable c) (a b : α) :
    @ite α c i1 a b = @ite α c i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

lemma iteF {α : Type} (i : Decidable False) (a b : α) : @ite α False i a b = b := by
  cases i with
  | isFalse _ => rfl
  | isTrue h => exact h.elim

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

section
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
  (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
include hg

lemma bal_s (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma bal_y (e : Fin m) :
    ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) =
      ∑ v : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = v.val then
        g (.inl v, .inr (.inl e)) else 0) := by
  have h := hg.2.2 (.inr (.inl e))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [sub_eq_zero] at h
  convert h.symm using 2
  all_goals first | exact ite_inst _ _ _ _ | exact Finset.univ_eq_attach T

lemma bal_t (f : {f : Fin m // f ∈ T}) :
    ∑ e : Fin m, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) = 1 := by
  have h := hg.2.2 (.inr (.inr f))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  convert h using 3
  exact ite_inst _ _ _ _

end


lemma unit_of_sum {ι : Type} (s : Finset ι) (h : ι → ℝ) (h0 : ∀ i, 0 ≤ h i)
    (hZ : ∀ i, ∃ z : ℤ, h i = z) (hs : ∑ i ∈ s, h i = 1) :
    ∃ i ∈ s, h i = 1 ∧ ∀ j ∈ s, j ≠ i → h j = 0 := by
  classical
  have hle : ∀ j ∈ s, h j ≤ 1 := fun j hj => hs ▸ Finset.single_le_sum (fun i _ => h0 i) hj
  have h01 : ∀ j ∈ s, h j = 0 ∨ h j = 1 := by
    intro j hj
    obtain ⟨z, hz⟩ := hZ j
    have a := h0 j; have b := hle j hj
    rw [hz] at a b ⊢
    have : (0 : ℤ) ≤ z := by exact_mod_cast a
    have : z ≤ 1 := by exact_mod_cast b
    interval_cases z <;> simp
  have hex : ∃ i ∈ s, h i = 1 := by
    by_contra hn
    push Not at hn
    have : ∑ i ∈ s, h i = 0 := Finset.sum_eq_zero (fun i hi => (h01 i hi).resolve_right (hn i hi))
    linarith
  obtain ⟨i, hi, hi1⟩ := hex
  refine ⟨i, hi, hi1, fun j hj hji => ?_⟩
  have hpair : h i + h j ≤ ∑ k ∈ s, h k := by
    rw [← Finset.sum_pair (Ne.symm hji)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · intro x _ _; exact h0 x
  rcases h01 j hj with h' | h'
  · exact h'
  · linarith

section
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
  (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
include hg

lemma off (a : WarmNode r T × WarmNode r T) (ha : ¬ warmAdj G r T a.1 a.2) : g a = 0 := by
  apply hg.2.1
  rw [warm_graph]
  simpa using ha

lemma rhs_eval (e : Fin m) :
    ∑ v : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = v.val then
        g (.inl v, .inr (.inl e)) else 0) = warmProjection G r T g e := by
  classical
  unfold warmProjection
  by_cases hr : G.head e ≠ r
  · rw [dif_pos hr, Finset.sum_eq_single ⟨G.head e, hr⟩]
    · by_cases he : e ∈ G.arcs
      · rw [if_pos ⟨he, rfl⟩]
      · rw [if_neg (fun h => he h.1)]
        symm; apply off G r T q g hg
        simp [warmAdj, he]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩; exact hb (Subtype.ext h2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hr]
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩; push Not at hr; exact v.2 (h2 ▸ hr)

end

theorem structure_of_integral {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (hZ : ∀ a, ∃ z : ℤ, g a = z) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      warmProjection G r T g = incidence R := by
  classical
  set P := warmProjection G r T g with hPdef
  have g0 : ∀ a, 0 ≤ g a := hg.1
  -- projection values
  have hPs : ∀ e (h : G.head e ≠ r), P e = g (.inl ⟨G.head e, h⟩, .inr (.inl e)) := by
    intro e h; rw [hPdef]; unfold warmProjection; rw [dif_pos h]
  have hP0 : ∀ e, 0 ≤ P e := by
    intro e; rw [hPdef]; unfold warmProjection; split_ifs
    · exact g0 _
    · exact le_refl _
  have hPZ : ∀ e, ∃ z : ℤ, P e = z := by
    intro e; rw [hPdef]; unfold warmProjection; split_ifs
    · exact hZ _
    · exact ⟨0, by simp⟩
  have hParc : ∀ e, e ∉ G.arcs → P e = 0 := by
    intro e he; rw [hPdef]; unfold warmProjection; split_ifs with h
    · apply off G r T q g hg; simp [warmAdj, he]
    · rfl
  -- in-degree sums
  have hin : ∀ v : {v : Fin n // v ≠ r},
      ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val), P e = 1 := by
    intro v
    rw [← bal_s G r T q g hg v]
    apply Finset.sum_congr rfl
    intro e he
    simp only [Finset.mem_filter] at he
    rw [hPs e (he.2 ▸ v.2)]
    congr 3
    exact Subtype.ext he.2
  have hle1 : ∀ e, P e ≤ 1 := by
    intro e
    by_cases hr : G.head e = r
    · rw [hPdef]; unfold warmProjection; rw [dif_neg (not_not.2 hr)]; norm_num
    · by_cases he : e ∈ G.arcs
      · rw [← hin ⟨G.head e, hr⟩]
        exact Finset.single_le_sum (fun i _ => hP0 i) (Finset.mem_filter.2 ⟨he, rfl⟩)
      · rw [hParc e he]; norm_num
  have hP01 : ∀ e, P e = 0 ∨ P e = 1 := by
    intro e
    obtain ⟨z, hz⟩ := hPZ e
    have a := hP0 e; have b := hle1 e
    rw [hz] at a b ⊢
    have : (0 : ℤ) ≤ z := by exact_mod_cast a
    have : z ≤ 1 := by exact_mod_cast b
    interval_cases z <;> simp
  let R := G.arcs.filter (fun e => P e = 1)
  -- the sink side
  have hsink : ∀ f : {f : Fin m // f ∈ T}, ∑ e ∈ Finset.univ.filter
      (fun e => e ∈ G.arcs ∧ f.val ∈ pathEdges G T e), g (.inr (.inl e), .inr (.inr f)) = 1 := by
    intro f
    rw [Finset.sum_filter]; exact bal_t G r T q g hg f
  have hex := fun f => unit_of_sum _ _ (fun e => g0 (.inr (.inl e), .inr (.inr f)))
    (fun e => hZ _) (hsink f)
  choose σ hσmem hσ1 hσ0 using hex
  have hσm : ∀ f, σ f ∈ G.arcs ∧ f.val ∈ pathEdges G T (σ f) := fun f => by
    have := hσmem f; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  -- edge-node balance
  have hy : ∀ e, ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
      g (.inr (.inl e), .inr (.inr f)) else 0) = P e := by
    intro e; rw [bal_y G r T q g hg e, rhs_eval G r T q g hg e]
  have hyn : ∀ e f, 0 ≤ (if e ∈ G.arcs ∧ (f : {f : Fin m // f ∈ T}).val ∈ pathEdges G T e then
      g (.inr (.inl e), .inr (.inr f)) else 0) := by
    intro e f; split_ifs
    · exact g0 _
    · exact le_refl _
  have hσR : ∀ f, P (σ f) = 1 := by
    intro f
    have h1 : g (.inr (.inl (σ f)), .inr (.inr f)) ≤ P (σ f) := by
      rw [← hy (σ f)]
      have := Finset.single_le_sum (fun f' _ => hyn (σ f) f') (Finset.mem_univ f)
      rw [if_pos (hσm f)] at this
      exact this
    rw [hσ1 f] at h1
    exact le_antisymm (hle1 _) h1
  refine ⟨R, σ, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha hr
    have := (Finset.mem_filter.1 ha).2
    rw [hPdef] at this; unfold warmProjection at this
    rw [dif_neg (not_not.2 hr)] at this; norm_num at this
  · intro v hv
    obtain ⟨e, he, he1, he0⟩ := unit_of_sum _ P hP0 hPZ (hin ⟨v, hv⟩)
    simp only [Finset.mem_filter] at he
    refine ⟨e, ⟨Finset.mem_filter.2 ⟨he.1, he1⟩, he.2⟩, ?_⟩
    rintro e' ⟨he', hv'⟩
    have he'1 := (Finset.mem_filter.1 he').2
    by_contra hne
    have := he0 e' (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he').1, hv'⟩) hne
    rw [he'1] at this; norm_num at this
  · intro f f' hff
    by_contra hne
    have h2 : g (.inr (.inl (σ f)), .inr (.inr f)) + g (.inr (.inl (σ f)), .inr (.inr f')) ≤ P (σ f) := by
      rw [← hy (σ f)]
      have hsub : ({f, f'} : Finset {f : Fin m // f ∈ T}) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hyn (σ f) x)
      rw [Finset.sum_pair hne, if_pos (hσm f), if_pos (by rw [hff]; exact hσm f')] at this
      exact this
    rw [hσ1 f, hff, hσ1 f', ← hff] at h2
    linarith [hle1 (σ f)]
  · intro f
    exact ⟨Finset.mem_filter.2 ⟨(hσm f).1, hσR f⟩, (hσm f).2⟩
  · intro e he
    obtain ⟨heA, he1⟩ := Finset.mem_filter.1 he
    have hsum : ∑ f ∈ Finset.univ.filter (fun f : {f : Fin m // f ∈ T} =>
        e ∈ G.arcs ∧ f.val ∈ pathEdges G T e), g (.inr (.inl e), .inr (.inr f)) = 1 := by
      rw [Finset.sum_filter, hy e, he1]
    obtain ⟨f, hf, hf1, _⟩ := unit_of_sum _ (fun f => g (.inr (.inl e), .inr (.inr f)))
      (fun f => g0 _) (fun f => hZ _) hsum
    refine ⟨f, ?_⟩
    by_contra hne
    have hfm : e ∈ Finset.univ.filter (fun e => e ∈ G.arcs ∧ f.val ∈ pathEdges G T e) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact hf
    have := hσ0 f e hfm (Ne.symm hne)
    rw [hf1] at this; norm_num at this
  · funext e
    unfold incidence
    by_cases he : e ∈ R
    · rw [if_pos he]; exact (Finset.mem_filter.1 he).2
    · rw [if_neg he]
      rcases hP01 e with h | h
      · exact h
      · exfalso; apply he
        refine Finset.mem_filter.2 ⟨?_, h⟩
        by_contra hA; rw [hParc e hA] at h; norm_num at h

end IFS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (hZ : ∀ a, ∃ z : ℤ, g a = z) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      warmProjection G r T g = incidence R :=
  IFS.structure_of_integral G r T q g hg hZ
