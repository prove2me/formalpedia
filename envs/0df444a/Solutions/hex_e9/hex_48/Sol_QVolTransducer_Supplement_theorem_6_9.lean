-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_6_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:57:53.964577+00:00
-- url     : https://prove2.me/submissions/a18a716c-7e39-41c1-be84-56b003e79055

import Mathlib
import Definitions.hex_a8.hex_61.Def_mm_basic



namespace T69Aux

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

lemma pow_entry_nonneg (P : Matrix Ω Ω ℝ) (hP : ∀ x y, 0 ≤ P x y) (t : ℕ) :
    ∀ x y, 0 ≤ (P ^ t) x y := by
  induction t with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (ih x z) (hP z y))

lemma vecMul_eq_of_db (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : MarkovMixing.IsStochastic P)
    (hrev : MarkovMixing.DetailedBalance P π) : Matrix.vecMul π P = π := by
  funext y
  simp only [Matrix.vecMul, dotProduct]
  calc ∑ x, π x * P x y = ∑ x, π y * P y x := Finset.sum_congr rfl (fun x _ => hrev x y)
    _ = π y * ∑ x, P y x := by rw [Finset.mul_sum]
    _ = π y := by rw [hP.2 y, mul_one]

lemma vecMul_pow_eq (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (h : Matrix.vecMul π P = π) (t : ℕ) :
    Matrix.vecMul π (P ^ t) = π := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]

lemma pos_of_irred (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : MarkovMixing.IsStochastic P)
    (hirr : MarkovMixing.Irreducible P) (hπ : MarkovMixing.IsDist π)
    (hrev : MarkovMixing.DetailedBalance P π) : ∀ x, 0 < π x := by
  intro x
  obtain ⟨y0, hy0⟩ : ∃ y, 0 < π y := by
    by_contra h
    push Not at h
    have : ∑ y, π y ≤ 0 := Finset.sum_nonpos (fun y _ => h y)
    linarith [hπ.2]
  obtain ⟨t, ht⟩ := hirr y0 x
  have hstat := vecMul_pow_eq P π (vecMul_eq_of_db P π hP hrev) t
  have hx : π x = ∑ y, π y * (P ^ t) y x := by
    have := congrFun hstat x
    simp only [Matrix.vecMul, dotProduct] at this
    exact this.symm
  rw [hx]
  have hnn := pow_entry_nonneg P hP.1 t
  calc 0 < π y0 * (P ^ t) y0 x := mul_pos hy0 ht
    _ ≤ ∑ y, π y * (P ^ t) y x :=
      Finset.single_le_sum (f := fun y => π y * (P ^ t) y x)
        (fun y _ => mul_nonneg (hπ.1 y) (hnn y x)) (Finset.mem_univ y0)

lemma reach_of_pow (P : Matrix Ω Ω ℝ) (t : ℕ) :
    ∀ x y, (P ^ t) x y ≠ 0 → (SimpleGraph.fromRel fun x y => P x y ≠ 0).Reachable x y := by
  induction t with
  | zero =>
    intro x y h
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hxy
    · rw [hxy]
    · exact absurd rfl h
  | succ t ih =>
    intro x y h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (P ^ t) x z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : P z y ≠ 0 := right_ne_zero_of_mul hz
    refine (ih x z h1).trans ?_
    by_cases hzy : z = y
    · rw [hzy]
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromRel_adj]; exact ⟨hzy, Or.inl h2⟩)

end T69Aux

theorem solution {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P P' : Matrix Ω Ω ℝ) (π π' : Ω → ℝ)
    (hP : MarkovMixing.IsStochastic P) (hP' : MarkovMixing.IsStochastic P')
    (hirr : MarkovMixing.Irreducible P) (hirr' : MarkovMixing.Irreducible P')
    (hπ : MarkovMixing.IsDist π) (hπ' : MarkovMixing.IsDist π')
    (hrev : MarkovMixing.DetailedBalance P π) (hrev' : MarkovMixing.DetailedBalance P' π')
    (hsupp : ∀ x y, P x y ≠ 0 ↔ P' x y ≠ 0) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1 / (32 * ((SimpleGraph.fromRel fun x y => P x y ≠ 0).diam : ℝ)))
    (hratio : ∀ x y, P x y ≠ 0 → x ≠ y → |P' x y / P x y - 1| ≤ η) :
    ∀ x, (1 / 2) * ∑ y, |P x y - P' x y| ≤ η ∧
      |π' x / π x - 1| < 3 * ((SimpleGraph.fromRel fun x y => P x y ≠ 0).diam : ℝ) * η := by
  set G := SimpleGraph.fromRel fun x y => P x y ≠ 0 with hG
  -- Part 1: total variation bound
  have htv : ∀ x, (1 / 2) * ∑ y, |P x y - P' x y| ≤ η := by
    intro x
    have hoff : ∀ y, y ≠ x → |P x y - P' x y| ≤ η * P x y := by
      intro y hy
      by_cases h0 : P x y = 0
      · have h0' : P' x y = 0 := by
          by_contra h
          exact ((hsupp x y).mpr h) h0
        rw [h0, h0']
        simp
      · have hpos : 0 < P x y := lt_of_le_of_ne (hP.1 x y) (Ne.symm h0)
        have hr := hratio x y h0 (Ne.symm hy)
        have heq : P x y - P' x y = -(P x y * (P' x y / P x y - 1)) := by
          field_simp
          ring
        rw [heq, abs_neg, abs_mul, abs_of_pos hpos]
        nlinarith [hr]
    have hsumoff : ∑ y ∈ Finset.univ.erase x, |P x y - P' x y| ≤
        η * ∑ y ∈ Finset.univ.erase x, P x y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun y hy => hoff y (Finset.ne_of_mem_erase hy))
    have hdiag : |P x x - P' x x| ≤ ∑ y ∈ Finset.univ.erase x, |P x y - P' x y| := by
      have h1 := hP.2 x
      have h2 := hP'.2 x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
      have : P x x - P' x x = ∑ y ∈ Finset.univ.erase x, (P' x y - P x y) := by
        rw [Finset.sum_sub_distrib]
        linarith
      rw [this]
      calc |∑ y ∈ Finset.univ.erase x, (P' x y - P x y)|
          ≤ ∑ y ∈ Finset.univ.erase x, |P' x y - P x y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y ∈ Finset.univ.erase x, |P x y - P' x y| := by
          apply Finset.sum_congr rfl
          intro y _
          rw [abs_sub_comm]
    have hrow : ∑ y ∈ Finset.univ.erase x, P x y ≤ 1 := by
      have h1 := hP.2 x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1
      linarith [hP.1 x x]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have := mul_le_mul_of_nonneg_left hrow hη0.le
    linarith
  -- Part 2: the stationary distributions
  have hpos := T69Aux.pos_of_irred P π hP hirr hπ hrev
  have hpos' := T69Aux.pos_of_irred P' π' hP' hirr' hπ' hrev'
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hπ.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, hne⟩
    obtain ⟨t, ht⟩ := hirr x y
    exact T69Aux.reach_of_pow P t x y ht.ne'
  have hediam : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hDpos : (0:ℝ) < (G.diam : ℝ) := by
    by_contra h
    push Not at h
    have hD0 : (G.diam : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hD0] at hη1
    simp at hη1
    linarith
  have hDη : (G.diam : ℝ) * η * 32 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hη1
    linarith
  have hD1 : (1:ℝ) ≤ (G.diam : ℝ) := by
    have : 0 < G.diam := by exact_mod_cast hDpos
    exact_mod_cast this
  set D : ℝ := (G.diam : ℝ) with hD
  set r : Ω → ℝ := fun x => π' x / π x with hr
  set ρ : ℝ := (1 - η) / (1 + η) with hρ
  have hη1' : η < 1 := by nlinarith [hD1, hDη, hη0]
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
  have hρ1 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hrpos : ∀ x, 0 < r x := fun x => div_pos (hpos' x) (hpos x)
  -- the edge estimate
  have hedge : ∀ u v, G.Adj u v → ρ * r u ≤ r v := by
    intro u v huv
    rw [hG, SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne', hor⟩ := huv
    have hdb := hrev u v
    have hdb' := hrev' u v
    have huv0 : P u v ≠ 0 ∧ P v u ≠ 0 := by
      rcases hor with h | h
      · refine ⟨h, ?_⟩
        intro h0
        rw [h0, mul_zero] at hdb
        exact h ((mul_eq_zero.mp hdb).resolve_left (hpos u).ne')
      · refine ⟨?_, h⟩
        intro h0
        rw [h0, mul_zero] at hdb
        exact h ((mul_eq_zero.mp hdb.symm).resolve_left (hpos v).ne')
    have hPuv : 0 < P u v := lt_of_le_of_ne (hP.1 u v) (Ne.symm huv0.1)
    have hPvu : 0 < P v u := lt_of_le_of_ne (hP.1 v u) (Ne.symm huv0.2)
    have hr1 := abs_le.mp (hratio u v huv0.1 hne')
    have hr2 := abs_le.mp (hratio v u huv0.2 (Ne.symm hne'))
    have hlow : (1 - η) * P u v ≤ P' u v := by
      have : 1 - η ≤ P' u v / P u v := by linarith [hr1.1]
      rwa [le_div_iff₀ hPuv] at this
    have hup : P' v u ≤ (1 + η) * P v u := by
      have : P' v u / P v u ≤ 1 + η := by linarith [hr2.2]
      rwa [div_le_iff₀ hPvu] at this
    have key : (1 - η) * π' u * π v ≤ (1 + η) * π' v * π u := by
      have hmul : (1 - η) * π' u * π v * P v u ≤ (1 + η) * π' v * π u * P v u := by
        calc (1 - η) * π' u * π v * P v u = (1 - η) * π' u * (π u * P u v) := by
              rw [hdb]; ring
          _ = π' u * π u * ((1 - η) * P u v) := by ring
          _ ≤ π' u * π u * P' u v :=
              mul_le_mul_of_nonneg_left hlow (mul_nonneg (hpos' u).le (hpos u).le)
          _ = π u * (π' v * P' v u) := by rw [← hdb']; ring
          _ ≤ π u * (π' v * ((1 + η) * P v u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup (hpos' v).le) (hpos u).le
          _ = (1 + η) * π' v * π u * P v u := by ring
      exact le_of_mul_le_mul_right hmul hPvu
    simp only [hr, hρ]
    rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith [hpos u]) (hpos v)]
    nlinarith [key, hpos u, hpos v]
  -- along walks
  have hwalk : ∀ u v (p : G.Walk u v), ρ ^ p.length * r u ≤ r v := by
    intro u v p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      calc ρ ^ p.length * ρ * r _ = ρ ^ p.length * (ρ * r _) := by ring
        _ ≤ ρ ^ p.length * r _ := mul_le_mul_of_nonneg_left (hedge _ _ h) (pow_nonneg hρ0 _)
        _ ≤ r _ := ih
  have hall : ∀ u v, ρ ^ G.diam * r u ≤ r v := by
    intro u v
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hle : G.dist u v ≤ G.diam := SimpleGraph.dist_le_diam hediam
    calc ρ ^ G.diam * r u ≤ ρ ^ p.length * r u := by
          apply mul_le_mul_of_nonneg_right _ (hrpos u).le
          rw [hp]
          exact pow_le_pow_of_le_one hρ0 hρ1 hle
      _ ≤ r v := hwalk u v p
  -- Bernoulli
  have hbern : 1 - 2 * D * η ≤ ρ ^ G.diam := by
    have ha : -2 ≤ ρ - 1 := by
      have : ρ - 1 = -(2 * η / (1 + η)) := by
        simp only [hρ]
        field_simp
        ring
      rw [this, neg_le_neg_iff, div_le_iff₀ (by linarith)]
      linarith
    have := one_add_mul_le_pow ha G.diam
    rw [add_sub_cancel] at this
    have h2 : (G.diam : ℝ) * (ρ - 1) ≥ -(2 * D * η) := by
      have : ρ - 1 ≥ -(2 * η) := by
        have : ρ - 1 = -(2 * η / (1 + η)) := by
          simp only [hρ]
          field_simp
          ring
        rw [this, ge_iff_le, neg_le_neg_iff, div_le_iff₀ (by linarith)]
        nlinarith
      rw [← hD]
      nlinarith
    linarith
  -- weighted sum of r equals 1
  have hsum_r : ∑ x, π x * r x = ∑ x, π x := by
    rw [hπ.2, ← hπ'.2]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hr]
    field_simp [(hpos x).ne']
  obtain ⟨xmax, hxmax⟩ : ∃ x, 1 ≤ r x := by
    by_contra h
    push Not at h
    have : ∑ x, π x * r x < ∑ x, π x := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      nlinarith [h x, hpos x]
    linarith
  obtain ⟨xmin, hxmin⟩ : ∃ x, r x ≤ 1 := by
    by_contra h
    push Not at h
    have : ∑ x, π x < ∑ x, π x * r x := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      nlinarith [h x, hpos x]
    linarith
  intro x
  refine ⟨htv x, ?_⟩
  have hlow : 1 - 2 * D * η ≤ r x := by
    have := hall xmax x
    have h0 : 0 ≤ ρ ^ G.diam := pow_nonneg hρ0 _
    nlinarith
  have hup : (1 - 2 * D * η) * r x ≤ 1 := by
    have := hall x xmin
    have := mul_le_mul_of_nonneg_right hbern (hrpos x).le
    linarith
  have hDη' : 0 < D * η := mul_pos hDpos hη0
  show |r x - 1| < 3 * D * η
  rw [abs_lt]
  constructor
  · nlinarith
  · by_contra hc
    push Not at hc
    have h12 : 0 ≤ 1 - 2 * D * η := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) h12]
