-- Prove2me | solution 1 for Ilic2026.line_harmonic_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:50:39.222043+00:00
-- url     : https://prove2.me/submissions/f25ea289-80ea-484b-8cdf-9249047351a4

import Theorems.hex_b7.hex_94.Thm_Ilic2026_line_degree
import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.GGen

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma dg_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [dg_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.natCast_card_filter]

lemma sum_darts_prod [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) :
    ∑ d : G.Dart, F d.fst d.snd = ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if G.Adj v w then F v w else 0),
    ← Finset.sum_filter]
  have himg : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
      = Finset.univ.image (Dart.toProd : G.Dart → V × V) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [himg, Finset.sum_image (fun x _ y _ h => Dart.toProd_injective h)]

lemma sum_darts_edge2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ d : G.Dart, F d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => F d.fst d.snd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp only [Dart.symm_mk, Prod.swap_prod_mk, Sym2.lift_mk]
    rw [hF v u]
    ring

lemma sum_edges_eq_half [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet}
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = 1 / 2 * ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  classical
  have h1 := sum_darts_edge2 G F hF
  have h2 := sum_darts_prod G F
  rw [← h2, h1, ← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul]
  congr!


end Ilic2026.GGen

open SimpleGraph

namespace Ilic2026.Line

open Ilic2026 Ilic2026.GGen

variable {V : Type*}

/-- The number of edges at a vertex is its degree. -/
lemma inc_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (v : V) :
    ∑ f : G.edgeSet, (if v ∈ (f : Sym2 V) then (1 : ℝ) else 0) = dg G v := by
  rw [dg_eq_degree, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter,
    Finset.natCast_card_filter]
  exact (Finset.sum_subtype G.edgeFinset (fun x => mem_edgeFinset)
    (fun a : Sym2 V => if v ∈ a then (1 : ℝ) else 0)).symm

/-- The number of ordered pairs of distinct edges at a vertex. -/
lemma pair_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (v : V) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
      = dg G v * (dg G v - 1) := by
  have inner : ∀ e : G.edgeSet,
      ∑ f : G.edgeSet, (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
        = (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * (dg G v - 1) := by
    intro e
    by_cases he : v ∈ (e : Sym2 V)
    · simp only [he, true_and, if_true, one_mul]
      rw [← inc_count G v, eq_sub_iff_add_eq]
      have h1 : ∀ f : G.edgeSet, (if v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
          = (if e ≠ f ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0) + (if e = f then 1 else 0) := by
        intro f
        by_cases hef : e = f
        · subst hef; simp [he]
        · simp [hef]
      rw [Finset.sum_congr rfl (fun f _ => h1 f), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    · simp [he]
  rw [Finset.sum_congr rfl (fun e _ => inner e), ← Finset.sum_mul, inc_count]

lemma sum_dg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, dg G v = 2 * (Nat.card G.edgeSet : ℝ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  have h' : ((∑ v, G.degree v : ℕ) : ℝ) = ((2 * Nat.card G.edgeSet : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun v _ => dg_eq_degree G v

section Lower

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]

/-- The degree of an edge in the line graph is at least the degree of each of its ends. -/
lemma xge (hδ : ∀ v, 2 ≤ dg G v) (e : G.edgeSet) (w : V) (hw : w ∈ (e : Sym2 V)) :
    dg G w ≤ dg G.lineGraph e := by
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hw
  rw [Ilic2026.line_degree G e w u hu]
  linarith [hδ u]

lemma x2 (hδ : ∀ v, 2 ≤ dg G v) (e : G.edgeSet) : 2 ≤ dg G.lineGraph e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have := xge G hδ ⟨s(u, v), he⟩ u (Sym2.mem_mk_left u v)
    linarith [hδ u]

lemma T1 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
      = (Fintype.card G.edgeSet : ℝ) := by
  have h : ∀ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0) = 1 := by
    intro e
    have hx := x2 G hδ e
    have h1 : ∀ f : G.edgeSet, (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
        = 1 / dg G.lineGraph e * (if G.lineGraph.Adj e f then (1 : ℝ) else 0) := by
      intro f; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun f _ => h1 f), ← Finset.mul_sum, ← dg_eq_sum]
    have : dg G.lineGraph e ≠ 0 := by linarith
    field_simp
  rw [Finset.sum_congr rfl (fun e _ => h e)]
  simp

lemma T2 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 1 / dg G.lineGraph f else 0)
      = (Fintype.card G.edgeSet : ℝ) := by
  rw [Finset.sum_comm, ← T1 G hδ]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [G.lineGraph.adj_comm e f]

lemma T3 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then
          ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0)
      ≤ 2 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V := by
  have hnn : ∀ (e f : G.edgeSet) (v : V),
      0 ≤ (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
    intro e f v
    split_ifs
    · have := hδ v
      positivity
    · exact le_rfl
  calc ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then
          ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0)
      ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet, ∑ v,
          (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
        split_ifs with hadj
        · have hne : e ≠ f := (lineGraph_adj_iff_exists.mp hadj).1
          simp [hne]
        · exact Finset.sum_nonneg fun v _ => hnn e f v
    _ = ∑ v, ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
        rw [Finset.sum_congr rfl fun (e : G.edgeSet) _ => Finset.sum_comm (s := Finset.univ)
          (t := Finset.univ)
          (f := fun (f : G.edgeSet) (v : V) =>
            if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)]
        exact Finset.sum_comm
    _ = ∑ v, (dg G v - 1) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : ∀ e f : G.edgeSet,
            (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
              = 1 / dg G v *
                (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0) := by
          intro e f; split_ifs <;> simp
        simp only [h1, ← Finset.mul_sum]
        rw [pair_count]
        have : dg G v ≠ 0 := by linarith [hδ v]
        field_simp
    _ = 2 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V := by
        rw [Finset.sum_sub_distrib, sum_dg, Nat.card_eq_fintype_card]
        simp

lemma phi_ge (hδ : ∀ v, 2 ≤ dg G v) (e f : G.edgeSet) (w : V) (hwe : w ∈ (e : Sym2 V))
    (hwf : w ∈ (f : Sym2 V)) :
    1 / dg G w
      ≤ ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
  have h := Finset.single_le_sum
    (f := fun v => if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
    (s := Finset.univ)
    (fun v _ => by
      split_ifs
      · have := hδ v
        positivity
      · exact le_rfl)
    (Finset.mem_univ w)
  simpa [hwe, hwf] using h

/-- Lemma 2.1 with `λ = d(w)` for a common end `w` of the two edges. -/
lemma B_le_A (hδ : ∀ v, 2 ≤ dg G v) (e f : G.edgeSet) (hadj : G.lineGraph.Adj e f) :
    1 / dg G.lineGraph e + 1 / dg G.lineGraph f
        - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      ≤ 1 / max (dg G.lineGraph e) (dg G.lineGraph f) := by
  obtain ⟨-, w, hwe, hwf⟩ := lineGraph_adj_iff_exists.mp hadj
  have hw2 := hδ w
  have hxe := xge G hδ e w hwe
  have hxf := xge G hδ f w hwf
  have hphi := phi_ge G hδ e f w hwe hwf
  rcases le_total (dg G.lineGraph e) (dg G.lineGraph f) with h | h
  · rw [max_eq_right h]
    have : 1 / dg G.lineGraph e ≤ 1 / dg G w := one_div_le_one_div_of_le (by linarith) hxe
    linarith
  · rw [max_eq_left h]
    have : 1 / dg G.lineGraph f ≤ 1 / dg G w := one_div_le_one_div_of_le (by linarith) hxf
    linarith

lemma lowerB (hδ : ∀ v, 2 ≤ dg G v) :
    (Fintype.card V : ℝ) ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0) := by
  have h1 := T1 G hδ
  have h2 := T2 G hδ
  have h3 := T3 G hδ
  have h : ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0)
      = ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
        + ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then 1 / dg G.lineGraph f else 0)
        - ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then
            ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  rw [h, h1, h2]
  linarith

lemma lowerA (hδ : ∀ v, 2 ≤ dg G v) :
    (Fintype.card V : ℝ) ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0) := by
  refine (lowerB G hδ).trans (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_)
  split_ifs with h
  · exact B_le_A G hδ e f h
  · exact le_rfl

/-! ### The equality case -/

lemma A_le_H {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 / max x y ≤ 2 / (x + y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total x y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma A_eq_H {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 1 / max x y = 2 / (x + y)) : x = y := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  rcases le_total x y with h' | h'
  · rw [max_eq_right h'] at h; linarith
  · rw [max_eq_left h'] at h; linarith

lemma upperH (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0)
    ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0) := by
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
  split_ifs
  · exact A_le_H (by linarith [x2 G hδ e]) (by linarith [x2 G hδ f])
  · exact le_rfl

/-- If the harmonic double sum of the line graph equals `n`, every degree is `2`. -/
lemma all_two_of_eq (hδ : ∀ v, 2 ≤ dg G v)
    (hH : ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0)
        = Fintype.card V) :
    ∀ v, dg G v = 2 := by
  have hB := lowerB G hδ
  have hBA : ∀ e f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0)
      ≤ (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0) := by
    intro e f
    split_ifs with h
    · exact B_le_A G hδ e f h
    · exact le_rfl
  have hAH : ∀ e f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0)
      ≤ (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0) := by
    intro e f
    split_ifs
    · exact A_le_H (by linarith [x2 G hδ e]) (by linarith [x2 G hδ f])
    · exact le_rfl
  have sBA := Finset.sum_le_sum fun (e : G.edgeSet) (_ : e ∈ Finset.univ) =>
    Finset.sum_le_sum fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hBA e f
  have sAH := Finset.sum_le_sum fun (e : G.edgeSet) (_ : e ∈ Finset.univ) =>
    Finset.sum_le_sum fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hAH e f
  have eqA := le_antisymm sAH (by linarith)
  have eqB := le_antisymm sBA (by linarith)
  have pAH : ∀ e f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0)
      = (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0) := by
    intro e f
    have h1 := (Finset.sum_eq_sum_iff_of_le
      (fun (e : G.edgeSet) (_ : e ∈ Finset.univ) =>
        Finset.sum_le_sum fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hAH e f)).mp eqA
    exact (Finset.sum_eq_sum_iff_of_le (fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hAH e f)).mp
      (h1 e (Finset.mem_univ e)) f (Finset.mem_univ f)
  have pBA : ∀ e f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0)
      = (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0) := by
    intro e f
    have h1 := (Finset.sum_eq_sum_iff_of_le
      (fun (e : G.edgeSet) (_ : e ∈ Finset.univ) =>
        Finset.sum_le_sum fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hBA e f)).mp eqB
    exact (Finset.sum_eq_sum_iff_of_le (fun (f : G.edgeSet) (_ : f ∈ Finset.univ) => hBA e f)).mp
      (h1 e (Finset.mem_univ e)) f (Finset.mem_univ f)
  have hadj : ∀ e f : G.edgeSet, G.lineGraph.Adj e f → ∀ w, w ∈ (e : Sym2 V) →
      w ∈ (f : Sym2 V) → dg G.lineGraph e = dg G w := by
    intro e f h w hwe hwf
    have hxe2 := x2 G hδ e
    have hxf2 := x2 G hδ f
    have h1 := pAH e f
    rw [if_pos h, if_pos h] at h1
    have hxy : dg G.lineGraph e = dg G.lineGraph f := A_eq_H (by linarith) (by linarith) h1
    have h2 := pBA e f
    rw [if_pos h, if_pos h, ← hxy, max_self] at h2
    have hphi := phi_ge G hδ e f w hwe hwf
    have hge := xge G hδ e w hwe
    have hw2 := hδ w
    have h3 : 1 / dg G w ≤ 1 / dg G.lineGraph e := by linarith
    have h4 : dg G.lineGraph e ≤ dg G w :=
      (one_div_le_one_div (by linarith) (by linarith)).mp h3
    exact le_antisymm h4 hge
  intro u
  have hu : 2 ≤ G.degree u := by
    have := hδ u
    rw [dg_eq_degree] at this
    exact_mod_cast this
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega)
  have hwdeg : 2 ≤ G.degree w := by
    have := hδ w
    rw [dg_eq_degree] at this
    exact_mod_cast this
  obtain ⟨u', hu'mem, hu'ne⟩ := Finset.exists_mem_ne
    (s := G.neighborFinset w) (by rw [card_neighborFinset_eq_degree]; omega) u
  have hwu' : G.Adj w u' := (G.mem_neighborFinset w u').mp hu'mem
  have hef : G.lineGraph.Adj ⟨s(w, u), hw.symm⟩ ⟨s(w, u'), hwu'⟩ := by
    refine lineGraph_adj_iff_exists.mpr ⟨?_, w, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro h
    have h' : s(w, u) = s(w, u') := congrArg Subtype.val h
    exact hu'ne (Sym2.congr_right.mp h').symm
  have h5 := hadj _ _ hef w (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  rw [Ilic2026.line_degree G ⟨s(w, u), hw.symm⟩ w u rfl] at h5
  linarith

/-- If every degree is `2`, the harmonic double sum of the line graph equals `n`. -/
lemma eq_of_all_two (h2 : ∀ v, dg G v = 2) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0)
        = Fintype.card V := by
  have hx : ∀ e : G.edgeSet, dg G.lineGraph e = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Ilic2026.line_degree G ⟨s(u, v), he⟩ u v rfl, h2 u, h2 v]
      norm_num
  have h1 : ∀ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0) = 1 := by
    intro e
    have hs := dg_eq_sum G.lineGraph e
    rw [hx e] at hs
    have h3 : ∀ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0)
          = 1 / 2 * (if G.lineGraph.Adj e f then (1 : ℝ) else 0) := by
      intro f
      rw [hx e, hx f]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun f _ => h3 f), ← Finset.mul_sum, ← hs]
    norm_num
  rw [Finset.sum_congr rfl (fun e _ => h1 e)]
  have hs := sum_dg G
  rw [Finset.sum_congr rfl (fun v _ => h2 v), Nat.card_eq_fintype_card] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs ⊢
  linarith

end Lower

end Ilic2026.Line

open SimpleGraph Ilic2026 Ilic2026.GGen Ilic2026.Line

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, 2 ≤ G.degree v) :
    Ilic2026.harmonic G.lineGraph = (Fintype.card V : ℝ) / 2 ↔ ∀ v, G.degree v = 2 := by
  classical
  have hd2 : ∀ v, 2 ≤ dg G v := fun v => by rw [dg_eq_degree]; exact_mod_cast hδ v
  unfold Ilic2026.harmonic
  rw [sum_edges_eq_half G.lineGraph
    (fun e f => 2 / (dg G.lineGraph e + dg G.lineGraph f)) (fun e f => by simp only [add_comm])]
  constructor
  · intro h v
    have h' : ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 2 / (dg G.lineGraph e + dg G.lineGraph f) else 0)
          = Fintype.card V := by linarith
    have := all_two_of_eq G hd2 h' v
    rw [dg_eq_degree] at this
    exact_mod_cast this
  · intro h
    have h2 : ∀ v, dg G v = 2 := fun v => by rw [dg_eq_degree, h v]; norm_num
    rw [eq_of_all_two G h2]
    ring
