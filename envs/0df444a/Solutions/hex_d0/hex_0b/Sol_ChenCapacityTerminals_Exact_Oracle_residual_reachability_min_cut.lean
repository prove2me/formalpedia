-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.residual_reachability_min_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:51:17.543647+00:00
-- url     : https://prove2.me/submissions/e8321319-dfe0-49a2-a128-ae974e371a0b

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTResid

lemma wsplit (G : Network) (A C : Finset ℕ) :
    weight G A C = A.sum fun u => C.sum fun v => weight G {u} {v} := by
  unfold weight
  induction G.arcs with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have hin : ∀ u, (C.sum fun v => if e.tail ∈ ({u} : Finset ℕ) ∧ e.head ∈ ({v} : Finset ℕ)
        then e.capacity else 0) = if e.tail = u then (if e.head ∈ C then e.capacity else 0) else 0 := by
      intro u
      by_cases h1 : e.tail = u
      · subst h1
        simp only [mem_singleton, true_and, if_true]
        rw [sum_ite_eq]
      · simp [h1]
    have hout : (A.sum fun u => C.sum fun v => if e.tail ∈ ({u} : Finset ℕ) ∧ e.head ∈ ({v} : Finset ℕ)
        then e.capacity else 0) = if e.tail ∈ A ∧ e.head ∈ C then e.capacity else 0 := by
      rw [sum_congr rfl (fun u _ => hin u), sum_ite_eq]
      by_cases h1 : e.tail ∈ A <;> by_cases h2 : e.head ∈ C <;> simp [h1, h2]
    rw [← hout, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_add_distrib]

end CCTResid

open CCTResid in
theorem solution (G : Network) (r t : ℕ) (ht : t ∈ G.vertices)
    (g : ℕ → ℕ → ℝ) (val : ℝ)
    (hb : ∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v})
    (hc : ∀ v ∈ G.vertices, v ≠ r → v ≠ t →
      (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0)
    (hval : (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = val)
    -- g is a maximum flow: its value is attained by some r-to-t cut
    (hmax : ∃ X, PairSide G r t X ∧ cut G X = val) :
    -- the vertices not reachable from r in the residual graph of g form a minimum r-t sink side
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ G.vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => u ∈ G.vertices ∧ w ∈ G.vertices ∧
          (g u w < weight G {u} {w} ∨ 0 < g w u)) r v) ∧
      OptimalPair G r t Z ∧ cut G Z = val := by
  classical
  set V := G.vertices with hVdef
  set step : ℕ → ℕ → Prop := fun u w => u ∈ V ∧ w ∈ V ∧
    (g u w < weight G {u} {w} ∨ 0 < g w u) with hstep
  -- net flow into a sink side
  have into : ∀ X : Finset ℕ, X ⊆ V → r ∉ X → t ∈ X →
      ((V \ X).sum fun u => X.sum fun v => g u v) -
        (X.sum fun u => (V \ X).sum fun v => g u v) = val := by
    intro X hXV hrX htX
    have h1 : (X.sum fun v => (V.sum fun u => g u v) - (V.sum fun w => g v w)) = val := by
      rw [sum_eq_single t]
      · exact hval
      · intro v hv hvt
        exact hc v (hXV hv) (fun h => hrX (h ▸ hv)) hvt
      · intro h; exact absurd htX h
    have hin : ∀ v, (V.sum fun u => g u v) = ((V \ X).sum fun u => g u v) + X.sum fun u => g u v :=
      fun v => (sum_sdiff hXV).symm
    have hout : ∀ v, (V.sum fun w => g v w) = ((V \ X).sum fun w => g v w) + X.sum fun w => g v w :=
      fun v => (sum_sdiff hXV).symm
    simp_rw [hin, hout, sum_sub_distrib, sum_add_distrib] at h1
    have e1 : (X.sum fun v => (V \ X).sum fun u => g u v) =
        ((V \ X).sum fun u => X.sum fun v => g u v) := sum_comm
    have e2 : (X.sum fun v => X.sum fun u => g u v) = (X.sum fun v => X.sum fun w => g v w) := sum_comm
    linarith
  -- weak duality
  have weak : ∀ Y, PairSide G r t Y → val ≤ cut G Y := by
    rintro Y ⟨⟨hYV, -, hrY⟩, htY⟩
    have h := into Y hYV hrY htY
    have hA : ((V \ Y).sum fun u => Y.sum fun v => g u v) ≤
        (V \ Y).sum fun u => Y.sum fun v => weight G {u} {v} :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => (hb u v).2
    have hB : 0 ≤ (Y.sum fun u => (V \ Y).sum fun v => g u v) :=
      sum_nonneg fun u _ => sum_nonneg fun v _ => (hb u v).1
    have hc' : cut G Y = (V \ Y).sum fun u => Y.sum fun v => weight G {u} {v} := wsplit G _ _
    linarith
  -- t is not residually reachable: a cut of value val is saturated and has no backward flow
  obtain ⟨X, ⟨⟨hXV, -, hrX⟩, htX⟩, hXval⟩ := hmax
  have hsatX : ∀ u ∈ V \ X, ∀ v ∈ X, g u v = weight G {u} {v} ∧ g v u = 0 := by
    have h := into X hXV hrX htX
    have hc' : cut G X = (V \ X).sum fun u => X.sum fun v => weight G {u} {v} := wsplit G _ _
    have hA : ((V \ X).sum fun u => X.sum fun v => (weight G {u} {v} - g u v)) = 0 ∧
        (X.sum fun u => (V \ X).sum fun v => g u v) = 0 := by
      have hA0 : 0 ≤ ((V \ X).sum fun u => X.sum fun v => (weight G {u} {v} - g u v)) :=
        sum_nonneg fun u _ => sum_nonneg fun v _ => by linarith [(hb u v).2]
      have hB0 : 0 ≤ (X.sum fun u => (V \ X).sum fun v => g u v) :=
        sum_nonneg fun u _ => sum_nonneg fun v _ => (hb u v).1
      have hsub : ((V \ X).sum fun u => X.sum fun v => (weight G {u} {v} - g u v)) =
          ((V \ X).sum fun u => X.sum fun v => weight G {u} {v}) -
            (V \ X).sum fun u => X.sum fun v => g u v := by
        simp only [sum_sub_distrib]
      constructor <;> linarith
    intro u hu v hv
    constructor
    · have := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg fun v _ => by
        linarith [(hb u v).2])).mp hA.1 u hu
      have := (sum_eq_zero_iff_of_nonneg (fun v _ => by linarith [(hb u v).2])).mp this v hv
      linarith
    · have := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg fun v _ => (hb u v).1)).mp hA.2 v hv
      exact (sum_eq_zero_iff_of_nonneg (fun w _ => (hb v w).1)).mp this u hu
  have hreachX : ∀ v, Relation.ReflTransGen step r v → v ∉ X := by
    intro v hv
    induction hv with
    | refl => exact hrX
    | tail _ hst ih =>
      rename_i u w _
      obtain ⟨huV, hwV, hcase⟩ := hst
      intro hwX
      obtain ⟨h1, h2⟩ := hsatX u (mem_sdiff.mpr ⟨huV, ih⟩) w hwX
      rcases hcase with h | h
      · linarith
      · linarith
  have htR : ¬ Relation.ReflTransGen step r t := fun h => hreachX t h htX
  -- the residual-unreachable set
  let Z := V.filter fun v => ¬ Relation.ReflTransGen step r v
  have hZV : Z ⊆ V := filter_subset _ _
  have htZ : t ∈ Z := mem_filter.mpr ⟨ht, htR⟩
  have hrZ : r ∉ Z := fun h => (mem_filter.mp h).2 Relation.ReflTransGen.refl
  have hside : PairSide G r t Z := ⟨⟨hZV, ⟨t, htZ⟩, hrZ⟩, htZ⟩
  have hcutZ : cut G Z = val := by
    have h := into Z hZV hrZ htZ
    have hc' : cut G Z = (V \ Z).sum fun u => Z.sum fun v => weight G {u} {v} := wsplit G _ _
    have hR : ∀ u ∈ V \ Z, Relation.ReflTransGen step r u ∧ u ∈ V := by
      intro u hu
      obtain ⟨huV, huZ⟩ := mem_sdiff.mp hu
      refine ⟨?_, huV⟩
      by_contra hn
      exact huZ (mem_filter.mpr ⟨huV, hn⟩)
    have hA : ((V \ Z).sum fun u => Z.sum fun v => g u v) =
        (V \ Z).sum fun u => Z.sum fun v => weight G {u} {v} := by
      apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro v hv
      obtain ⟨hvV, hvn⟩ := mem_filter.mp hv
      by_contra hne
      have hlt : g u v < weight G {u} {v} := lt_of_le_of_ne (hb u v).2 hne
      exact hvn ((hR u hu).1.tail ⟨(hR u hu).2, hvV, Or.inl hlt⟩)
    have hB : (Z.sum fun u => (V \ Z).sum fun v => g u v) = 0 := by
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro w hw
      obtain ⟨huV, hun⟩ := mem_filter.mp hu
      by_contra hne
      have hpos : 0 < g u w := lt_of_le_of_ne (hb u w).1 (Ne.symm hne)
      exact hun ((hR w hw).1.tail ⟨(hR w hw).2, huV, Or.inr hpos⟩)
    linarith
  refine ⟨Z, fun v => ?_, ⟨hside, fun Y hY => hcutZ ▸ weak Y hY⟩, hcutZ⟩
  simp only [Z, mem_filter, step]
