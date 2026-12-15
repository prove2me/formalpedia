-- Prove2me | solution 1 for L1ResistanceCount.Counting.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:47:19.30158+00:00
-- url     : https://prove2.me/submissions/cdc2e0f0-b8e1-41a3-9342-71583c0a5b34

import Mathlib
import Definitions.hex_08.hex_15.Def_L1ResistanceCount_Counting_Obstacle

open scoped BigOperators
open L1ResistanceCount.Counting Matrix

namespace M313

variable {n m : ℕ}

/-- edge bilinear form -/
noncomputable def P (G : WeightedGraph n m) (y z : Vector n) : ℝ :=
  ∑ e, G.w e * (y (G.head e) - y (G.tail e)) * (z (G.head e) - z (G.tail e))

lemma inc_mulVec (G : WeightedGraph n m) (z : Vector n) (e : Fin m) :
    (G.incidence.mulVec z) e = z (G.head e) - z (G.tail e) := by
  have hne := G.head_ne_tail e
  simp only [EffResSparsify.Sampling.WGraph.incidence, Matrix.mulVec, dotProduct]
  have : ∀ x : Fin n, (if x = G.head e then (1:ℝ) else if x = G.tail e then -1 else 0) * z x
      = (if x = G.head e then z (G.head e) else 0) - (if x = G.tail e then z (G.tail e) else 0) := by
    intro x
    by_cases h1 : x = G.head e
    · subst h1; simp [hne]
    · by_cases h2 : x = G.tail e
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma dot_lap (G : WeightedGraph n m) (y z : Vector n) :
    dot y (G.laplacian.mulVec z) = P G y z := by
  have h1 : dot y (G.laplacian.mulVec z) = y ⬝ᵥ (G.laplacian *ᵥ z) := rfl
  rw [h1, EffResSparsify.Sampling.WGraph.laplacian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [EffResSparsify.Sampling.WGraph.weightMatrix, Matrix.mulVec_diagonal, dotProduct, P,
    inc_mulVec]
  refine Finset.sum_congr rfl fun e _ => by ring

lemma quad_eq (G : WeightedGraph n m) (z : Vector n) :
    quadratic G.laplacian z = P G z z := dot_lap G z z

lemma P_nonneg (G : WeightedGraph n m) (z : Vector n) : 0 ≤ P G z z := by
  unfold P
  refine Finset.sum_nonneg fun e _ => ?_
  have := G.w_pos e
  rw [mul_assoc]; exact mul_nonneg this.le (mul_self_nonneg _)

lemma P_symm (G : WeightedGraph n m) (y z : Vector n) : P G y z = P G z y := by
  unfold P; exact Finset.sum_congr rfl fun e _ => by ring

lemma lap_apply (G : WeightedGraph n m) (z : Vector n) (v : Fin n) :
    G.laplacian.mulVec z v = P G (unitVector v) z := by
  rw [← dot_lap]
  simp [dot, unitVector]

lemma sum_lap (G : WeightedGraph n m) (z : Vector n) :
    ∑ v, G.laplacian.mulVec z v = 0 := by
  have : ∑ v, G.laplacian.mulVec z v = dot (fun _ => 1) (G.laplacian.mulVec z) := by
    simp [dot]
  rw [this, dot_lap]; simp [P]

lemma sum_unit (s : Fin n) : ∑ v, unitVector s v = 1 := by
  simp [unitVector]

/-- (Lz)_v ≤ 0 when z ≥ 0 and z_v = 0 -/
lemma lap_nonpos (G : WeightedGraph n m) (z : Vector n) (hz : nonnegative z) (v : Fin n)
    (hv : z v = 0) : G.laplacian.mulVec z v ≤ 0 := by
  rw [lap_apply]
  unfold P
  refine Finset.sum_nonpos fun e _ => ?_
  have hw := (G.w_pos e).le
  have hne := G.head_ne_tail e
  by_cases h1 : G.head e = v
  · have h2 : G.tail e ≠ v := fun h => hne (h1.trans h.symm)
    simp only [unitVector, h1, if_true, if_neg h2]
    rw [hv]
    have := hz (G.tail e)
    nlinarith
  · by_cases h2 : G.tail e = v
    · simp only [unitVector, h2, if_true, if_neg h1]
      rw [hv]
      have := hz (G.head e)
      nlinarith
    · simp [unitVector, h1, h2]

/-- |(L d)_v| ≤ degree v * 2c if |d| ≤ c -/
lemma lap_abs_le (G : WeightedGraph n m) (d : Vector n) (c : ℝ) (hd : ∀ u, |d u| ≤ c) (v : Fin n) :
    |G.laplacian.mulVec d v| ≤ degree G v * (2 * c) := by
  rw [lap_apply]
  unfold P degree
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hw := (G.w_pos e).le
  have hne := G.head_ne_tail e
  have hb : |d (G.head e) - d (G.tail e)| ≤ 2 * c := by
    have := abs_sub (d (G.head e)) (d (G.tail e))
    linarith [hd (G.head e), hd (G.tail e)]
  by_cases h1 : G.head e = v
  · have h2 : G.tail e ≠ v := fun h => hne (h1.trans h.symm)
    simp only [unitVector, h1, if_true, if_neg h2, true_or]
    rw [← h1]
    rw [abs_mul, abs_mul, abs_of_nonneg hw]; norm_num
    exact mul_le_mul_of_nonneg_left hb hw
  · by_cases h2 : G.tail e = v
    · simp only [unitVector, h2, if_true, if_neg h1, or_true]
      rw [← h2]
      rw [abs_mul, abs_mul, abs_of_nonneg hw]; norm_num
      exact mul_le_mul_of_nonneg_left hb hw
    · simp [unitVector, h1, h2]

noncomputable def Acst (G : WeightedGraph n m) : ℝ := ∑ e, Real.sqrt (1 / G.w e)

lemma Acst_nonneg (G : WeightedGraph n m) : 0 ≤ Acst G :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma edge_bound (G : WeightedGraph n m) (z : Vector n) (e : Fin m) :
    |z (G.head e) - z (G.tail e)| ≤ Acst G * Real.sqrt (P G z z) := by
  have hw := G.w_pos e
  have hterm : G.w e * (z (G.head e) - z (G.tail e)) * (z (G.head e) - z (G.tail e)) ≤ P G z z := by
    unfold P
    refine Finset.single_le_sum (f := fun e => G.w e * (z (G.head e) - z (G.tail e)) *
      (z (G.head e) - z (G.tail e))) (fun e _ => ?_) (Finset.mem_univ e)
    have := G.w_pos e
    rw [mul_assoc]; exact mul_nonneg this.le (mul_self_nonneg _)
  have h2 : (z (G.head e) - z (G.tail e)) ^ 2 ≤ P G z z * (1 / G.w e) := by
    rw [mul_one_div, le_div_iff₀ hw]; nlinarith
  have h3 := Real.abs_le_sqrt h2
  rw [Real.sqrt_mul (P_nonneg G z)] at h3
  have h4 : Real.sqrt (1 / G.w e) ≤ Acst G := by
    unfold Acst
    exact Finset.single_le_sum (f := fun e => Real.sqrt (1 / G.w e))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ e)
  calc _ ≤ _ := h3
    _ = Real.sqrt (1 / G.w e) * Real.sqrt (P G z z) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)

lemma adj_bound (G : WeightedGraph n m) (z : Vector n) (u v : Fin n)
    (h : G.toSimpleGraph.Adj u v) : |z u - z v| ≤ Acst G * Real.sqrt (P G z z) := by
  rw [EffResSparsify.Sampling.WGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
  · subst he1 he2; exact edge_bound G z e
  · subst he1 he2; rw [abs_sub_comm]; exact edge_bound G z e

lemma walk_bound (G : WeightedGraph n m) (z : Vector n) {u v : Fin n}
    (p : G.toSimpleGraph.Walk u v) :
    |z u - z v| ≤ p.length * (Acst G * Real.sqrt (P G z z)) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have := adj_bound G z a b h
    have := abs_sub_le (z a) (z b) (z c)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma uniform_bound (G : WeightedGraph n m) (hG : G.IsConnected) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : Vector n, ∀ u v, |z u - z v| ≤ D * Real.sqrt (P G z z) := by
  classical
  let k : Fin n → Fin n → ℕ := fun u v => (hG.preconnected u v).some.length
  refine ⟨(∑ u, ∑ v, (k u v : ℝ)) * Acst G, mul_nonneg (by positivity) (Acst_nonneg G), ?_⟩
  intro z u v
  have h1 := walk_bound G z (hG.preconnected u v).some
  have h2 : (k u v : ℝ) ≤ ∑ u, ∑ v, (k u v : ℝ) := by
    calc (k u v : ℝ) ≤ ∑ v, (k u v : ℝ) :=
          Finset.single_le_sum (f := fun v => (k u v : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ v)
      _ ≤ _ := Finset.single_le_sum (f := fun u => ∑ v, (k u v : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_univ u)
  have h3 : 0 ≤ Acst G * Real.sqrt (P G z z) := mul_nonneg (Acst_nonneg G) (Real.sqrt_nonneg _)
  calc _ ≤ _ := h1
    _ ≤ (∑ u, ∑ v, (k u v : ℝ)) * (Acst G * Real.sqrt (P G z z)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

lemma obj_eq (G : WeightedGraph n m) (lam : ℝ) (s : Fin n) (z : Vector n) :
    obstacleObjective G lam s z = P G z z / 2 - z s + lam * ∑ v, z v := by
  rw [obstacleObjective, quad_eq]

lemma P_pert (G : WeightedGraph n m) (z d : Vector n) (t : ℝ) :
    P G (fun u => z u + t * d u) (fun u => z u + t * d u) = P G z z + 2 * t * P G d z + t ^ 2 * P G d d := by
  unfold P
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma obj_pert (G : WeightedGraph n m) (lam : ℝ) (s : Fin n) (z : Vector n) (v : Fin n) (t : ℝ) :
    obstacleObjective G lam s (fun u => z u + t * unitVector v u) =
      obstacleObjective G lam s z + t * (lam - residual G s z v) +
        t ^ 2 * (P G (unitVector v) (unitVector v) / 2) := by
  rw [obj_eq, obj_eq, P_pert, L1ResistanceCount.Counting.residual, Pi.sub_apply, lap_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_unit]
  have : unitVector v s = unitVector s v := by
    simp only [unitVector]; by_cases h : s = v
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this]; ring

lemma kkt (G : WeightedGraph n m) (lam : ℝ) (s : Fin n) (z : Vector n)
    (hz : IsObstacleMinimizer G lam s z) (v : Fin n) :
    residual G s z v ≤ lam ∧ (0 < z v → residual G s z v = lam) := by
  set b := P G (unitVector v) (unitVector v) / 2 with hb
  have hb0 : 0 ≤ b := by have := P_nonneg G (unitVector v); rw [hb]; linarith
  set a := lam - residual G s z v with ha
  have key : ∀ t : ℝ, (∀ u, 0 ≤ z u + t * unitVector v u) → 0 ≤ t * a + t ^ 2 * b := by
    intro t ht
    have := hz.2 _ ht
    rw [obj_pert, ← ha, ← hb] at this
    linarith
  have h1 : 0 ≤ a := by
    by_contra hneg
    push Not at hneg
    have := key (-a / (b + 1)) (by
      intro u
      have := hz.1 u
      have : 0 ≤ -a / (b + 1) * unitVector v u := by
        apply mul_nonneg
        · apply div_nonneg <;> linarith
        · simp only [unitVector]; split_ifs <;> norm_num
      linarith)
    have hb1 : 0 < b + 1 := by linarith
    have e : -a / (b + 1) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 / (b + 1) ^ 2) := by
      field_simp; ring
    rw [e] at this
    have : 0 < a ^ 2 / (b + 1) ^ 2 := div_pos (by nlinarith) (by positivity)
    linarith
  refine ⟨by linarith, fun hpos => ?_⟩
  by_contra hne
  have hapos : 0 < a := by
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exact absurd (by linarith) hne
  set t := -min (z v) (a / (b + 1)) with ht
  have hb1 : 0 < b + 1 := by linarith
  have hm : 0 < min (z v) (a / (b + 1)) := lt_min hpos (div_pos hapos hb1)
  have := key t (by
    intro u
    have := hz.1 u
    simp only [unitVector]
    split_ifs with h
    · subst h; rw [ht]; have := min_le_left (z u) (a / (b + 1)); linarith
    · linarith)
  have hmle : min (z v) (a / (b + 1)) ≤ a / (b + 1) := min_le_right _ _
  have hmb : min (z v) (a / (b + 1)) * b ≤ a / (b + 1) * b := mul_le_mul_of_nonneg_right hmle hb0
  have e2 : a / (b + 1) * b < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb1]; nlinarith
  have : t * a + t ^ 2 * b = -min (z v) (a / (b + 1)) * (a - min (z v) (a / (b + 1)) * b) := by
    rw [ht]; ring
  have : 0 < min (z v) (a / (b + 1)) * (a - min (z v) (a / (b + 1)) * b) :=
    mul_pos hm (by linarith)
  linarith

lemma sublevel_bound (G : WeightedGraph n m) (lam : ℝ) (s : Fin n) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ z : Vector n, ∀ u v, |z u - z v| ≤ D * Real.sqrt (P G z z))
    (hlamn : 1 < lam * n) (hn : 0 < n) (y : Vector n) (hy : nonnegative y)
    (hobj : obstacleObjective G lam s y ≤ 0) :
    ∀ v, y v ≤ 2 * D ^ 2 / (lam * n - 1) + 2 * D ^ 2 := by
  intro v
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v0, hv0⟩ := Finite.exists_min y
  set q := Real.sqrt (P G y y) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hQ : P G y y = q ^ 2 := (Real.sq_sqrt (P_nonneg G y)).symm
  rw [obj_eq, hQ] at hobj
  have h1 := hD y s v0
  have h2 := hD y v v0
  rw [← hq] at h1 h2
  have h1' : y s ≤ y v0 + D * q := by have := le_abs_self (y s - y v0); linarith
  have h2' : y v ≤ y v0 + D * q := by have := le_abs_self (y v - y v0); linarith
  have hsum : (n : ℝ) * y v0 ≤ ∑ u, y u := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun u (_ : u ∈ Finset.univ) => hv0 u)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hlam0 : 0 < lam := by
    by_contra h; push Not at h
    have : lam * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hv00 := hy v0
  have h3 : q ^ 2 / 2 - D * q + (lam * n - 1) * y v0 ≤ 0 := by nlinarith
  have h4 : 0 ≤ (lam * n - 1) * y v0 := mul_nonneg (by linarith) hv00
  have hq2 : q ≤ 2 * D := by nlinarith
  have h5 : y v0 ≤ 2 * D ^ 2 / (lam * n - 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  nlinarith

lemma P_cont (G : WeightedGraph n m) : Continuous fun z : Vector n => P G z z := by
  unfold P; fun_prop

lemma exists_min (G : WeightedGraph n m) (hG : G.IsConnected) (lam : ℝ) (s : Fin n)
    (hlamn : 1 < lam * n) (hn : 0 < n) : ∃ z, IsObstacleMinimizer G lam s z := by
  obtain ⟨D, hD0, hD⟩ := uniform_bound G hG
  set M := 2 * D ^ 2 / (lam * n - 1) + 2 * D ^ 2 with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ 2 * D ^ 2 / (lam * n - 1) := div_nonneg (by positivity) (by linarith)
    positivity
  let K : Set (Vector n) := Set.Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have h0K : (0 : Vector n) ∈ K := ⟨le_refl _, fun _ => hM0⟩
  have hcont : ContinuousOn (obstacleObjective G lam s) K := by
    have : obstacleObjective G lam s = fun z => P G z z / 2 - z s + lam * ∑ v, z v := by
      funext z; exact obj_eq G lam s z
    rw [this]
    apply Continuous.continuousOn
    have := P_cont G
    fun_prop
  obtain ⟨z0, hz0K, hmin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hcont
  refine ⟨z0, fun v => hz0K.1 v, fun y hy => ?_⟩
  by_cases hy0 : obstacleObjective G lam s y ≤ 0
  · have hyK : y ∈ K := ⟨fun v => hy v, fun v => sublevel_bound G lam s D hD0 hD hlamn hn y hy hy0 v⟩
    exact hmin hyK
  · have := hmin h0K
    have h00 : obstacleObjective G lam s 0 = 0 := by simp [obj_eq, P]
    simp only [Set.mem_setOf_eq, h00] at this
    linarith

lemma P_mid (G : WeightedGraph n m) (a b : Vector n) :
    P G a a + P G b b - 2 * P G (fun u => (a u + b u) / 2) (fun u => (a u + b u) / 2) =
      P G (fun u => a u - b u) (fun u => a u - b u) / 2 := by
  unfold P
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma P_shift (G : WeightedGraph n m) (a : Vector n) (c : ℝ) :
    P G (fun u => a u - c) (fun u => a u - c) = P G a a := by
  unfold P
  exact Finset.sum_congr rfl fun e _ => by ring

lemma unique_min (G : WeightedGraph n m) (hG : G.IsConnected) (lam : ℝ) (s : Fin n)
    (hlamn : 1 < lam * n) (z1 z2 : Vector n) (h1 : IsObstacleMinimizer G lam s z1)
    (h2 : IsObstacleMinimizer G lam s z2) : z1 = z2 := by
  obtain ⟨D, hD0, hD⟩ := uniform_bound G hG
  set mid : Vector n := fun u => (z1 u + z2 u) / 2
  have hmid : nonnegative mid := fun u => by
    have := h1.1 u; have := h2.1 u; simp only [mid]; positivity
  have a1 := h1.2 mid hmid
  have a2 := h1.2 z2 h2.1
  have a3 := h2.2 z1 h1.1
  have hsum : ∑ v, mid v = ((∑ v, z1 v) + ∑ v, z2 v) / 2 := by
    simp only [mid]; rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hPm := P_mid G z1 z2
  simp only [obj_eq] at a1 a2 a3
  rw [hsum] at a1
  have hd0 := P_nonneg G (fun u => z1 u - z2 u)
  have hd : P G (fun u => z1 u - z2 u) (fun u => z1 u - z2 u) = 0 := by
    simp only [mid] at a1 hPm
    nlinarith
  have hconst : ∀ u, z1 u - z2 u = z1 s - z2 s := by
    intro u
    have := hD (fun u => z1 u - z2 u) u s
    rw [hd, Real.sqrt_zero, mul_zero] at this
    have := abs_nonneg ((z1 u - z2 u) - (z1 s - z2 s))
    have h := abs_eq_zero.mp (by linarith : |(z1 u - z2 u) - (z1 s - z2 s)| = 0)
    linarith
  set c := z1 s - z2 s
  have hz2 : z2 = fun u => z1 u - c := by
    funext u; have := hconst u; linarith
  rw [hz2, P_shift] at a3 a2
  have hs : ∑ v, (z1 v - c) = ∑ v, z1 v - n * c := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hs] at a2 a3
  have hc : c * (lam * n - 1) = 0 := by nlinarith
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · exact h
    · linarith
  rw [hz2, hc0]; funext u; ring

lemma mem_support_iff {x : Vector n} {v : Fin n} : v ∈ support x ↔ x v ≠ 0 := by
  classical
  unfold support; simp

theorem main31 {n m : ℕ} (G : WeightedGraph n m) (hG : G.IsConnected)
    (lam : ℝ) (hlam : 1 / (n : ℝ) < lam) (hlam' : lam < 1 / 2) (s : Fin n) :
    (∃! z, IsObstacleMinimizer G lam s z) ∧
    IsObstacleMinimizer G lam s (obstaclePotential G lam s) ∧
    (∀ v, 0 ≤ exactResidual G lam s v ∧ exactResidual G lam s v ≤ lam) ∧
    (∑ v, exactResidual G lam s v) = 1 ∧
    (∀ v, 0 < obstaclePotential G lam s v → exactResidual G lam s v = lam) ∧
    ((support (obstaclePotential G lam s)).card : ℝ) ≤ 1 / lam ∧
    s ∈ support (obstaclePotential G lam s) ∧ exactResidual G lam s s = lam := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.pos_of_ne_zero fun h => by subst h; exact v.elim0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlamn : 1 < lam * n := by
    rw [div_lt_iff₀ hnr] at hlam; exact hlam
  have hlam0 : 0 < lam := by
    by_contra h; push Not at h
    have : lam * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hnr.le
    linarith
  obtain ⟨z0, hz0⟩ := exists_min G hG lam s hlamn hn
  have hex : ∃! z, IsObstacleMinimizer G lam s z :=
    ⟨z0, hz0, fun y hy => unique_min G hG lam s hlamn y z0 hy hz0⟩
  have hzmin : IsObstacleMinimizer G lam s (obstaclePotential G lam s) := by
    unfold obstaclePotential
    rw [dif_pos hex]
    exact hex.exists.choose_spec
  set z := obstaclePotential G lam s with hz
  have hres : ∀ v, exactResidual G lam s v = residual G s z v := fun v => rfl
  have hk := kkt G lam s z hzmin
  have hnonneg : ∀ v, 0 ≤ exactResidual G lam s v := by
    intro v
    rw [hres]
    rcases lt_or_eq_of_le (hzmin.1 v) with h | h
    · rw [(hk v).2 h]; exact hlam0.le
    · have := lap_nonpos G z hzmin.1 v h.symm
      simp only [L1ResistanceCount.Counting.residual, Pi.sub_apply]
      have : 0 ≤ unitVector s v := by simp only [unitVector]; split_ifs <;> norm_num
      linarith
  have hsum1 : (∑ v, exactResidual G lam s v) = 1 := by
    simp only [hres, L1ResistanceCount.Counting.residual, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, sum_unit, sum_lap]; ring
  have hposlam : ∀ v, 0 < z v → exactResidual G lam s v = lam := fun v h => (hk v).2 h
  have hsupp : ∀ v ∈ support z, exactResidual G lam s v = lam := by
    intro v hv
    rw [mem_support_iff] at hv
    exact hposlam v (lt_of_le_of_ne (hzmin.1 v) (Ne.symm hv))
  have hs : s ∈ support z := by
    rw [mem_support_iff]
    intro h0
    have h1 := lap_nonpos G z hzmin.1 s h0
    have h2 := (hk s).1
    simp only [L1ResistanceCount.Counting.residual, Pi.sub_apply, unitVector, if_true] at h2
    linarith
  refine ⟨hex, hzmin, fun v => ⟨hnonneg v, (hk v).1⟩, hsum1, hposlam, ?_, hs, hsupp s hs⟩
  have : ∑ v ∈ support z, exactResidual G lam s v ≤ ∑ v, exactResidual G lam s v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
  rw [Finset.sum_congr rfl hsupp, Finset.sum_const, nsmul_eq_mul, hsum1] at this
  rw [le_div_iff₀ hlam0]; exact this

theorem main38 {n m : ℕ} (G : WeightedGraph n m) (hG : G.IsConnected)
    (lam : ℝ) (hlam : 1 / (n : ℝ) < lam) (hlam' : lam < 1 / 2) (s : Fin n)
    (x : Vector n) (ξ : ℝ) (hx : nonnegative x)
    (herror : ∀ v, |x v - obstaclePotential G lam s v| ≤ ξ)
    (hsmall : ξ ≤ lam / (12 * maximumDegree G)) :
    support (roundedPotential x ξ) ⊆ support (obstaclePotential G lam s) ∧
    (∀ v, |roundedPotential x ξ v - obstaclePotential G lam s v| ≤ 3 * ξ) ∧
    (∀ v, 0 ≤ residual G s (roundedPotential x ξ) v ∧
      residual G s (roundedPotential x ξ) v ≤ (3 / 2 : ℝ) * lam) ∧
    (∑ v, residual G s (roundedPotential x ξ) v) = 1 := by
  obtain ⟨_, hzmin, hres, _, _, _, _, _⟩ := main31 G hG lam hlam hlam' s
  have hn : 0 < n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.pos_of_ne_zero fun h => by subst h; exact v.elim0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  set φ := obstaclePotential G lam s with hφ
  set r := roundedPotential x ξ with hr
  have hξ : 0 ≤ ξ := le_trans (abs_nonneg _) (herror ⟨0, hn⟩)
  have hrv : ∀ v, r v = if 2 * ξ < x v then x v else 0 := fun v => rfl
  have hrnn : nonnegative r := fun v => by rw [hrv]; split_ifs <;> [exact hx v; exact le_refl _]
  have hsub : support r ⊆ support φ := by
    intro v hv
    rw [mem_support_iff] at hv ⊢
    rw [hrv] at hv
    split_ifs at hv with h
    · have := herror v
      have := le_abs_self (x v - φ v)
      intro h0; linarith
    · exact absurd rfl hv
  have hclose : ∀ v, |r v - φ v| ≤ 3 * ξ := by
    intro v
    rw [hrv]
    have he := herror v
    split_ifs with h
    · linarith
    · have := hzmin.1 v
      rw [zero_sub, abs_neg, abs_of_nonneg this]
      have := le_abs_self (φ v - x v)
      rw [abs_sub_comm] at he
      linarith
  refine ⟨hsub, hclose, fun v => ?_, ?_⟩
  · have hdecomp : residual G s r v = exactResidual G lam s v - G.laplacian.mulVec (r - φ) v := by
      simp only [exactResidual, L1ResistanceCount.Counting.residual, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hL := lap_abs_le G (r - φ) (3 * ξ) (fun u => by simpa using hclose u) v
    have hdeg0 : 0 ≤ degree G v := by
      unfold degree
      exact Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (G.w_pos e).le; exact le_refl _]
    have hdegM : degree G v ≤ maximumDegree G :=
      le_csSup (Set.finite_range _).bddAbove ⟨v, rfl⟩
    have hbound : degree G v * (2 * (3 * ξ)) ≤ lam / 2 := by
      rcases le_or_gt (maximumDegree G) 0 with hM | hM
      · have : degree G v ≤ 0 := le_trans hdegM hM
        have : degree G v * (2 * (3 * ξ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg this (by positivity)
        linarith
      · rw [le_div_iff₀ (by positivity)] at hsmall
        have : degree G v * ξ ≤ maximumDegree G * ξ := mul_le_mul_of_nonneg_right hdegM hξ
        nlinarith
    have habs := le_abs_self (G.laplacian.mulVec (r - φ) v)
    have habs2 := neg_abs_le (G.laplacian.mulVec (r - φ) v)
    have hr1 := hres v
    constructor
    · by_cases hv : φ v = 0
      · have hrv0 : r v = 0 := by
          by_contra h
          have := hsub (mem_support_iff.mpr h)
          exact (mem_support_iff.mp this) hv
        have := lap_nonpos G r hrnn v hrv0
        simp only [L1ResistanceCount.Counting.residual, Pi.sub_apply]
        have : 0 ≤ unitVector s v := by simp only [unitVector]; split_ifs <;> norm_num
        linarith
      · have hpos : 0 < φ v := lt_of_le_of_ne (hzmin.1 v) (Ne.symm hv)
        have hl : exactResidual G lam s v = lam := (kkt G lam s φ hzmin v).2 hpos
        rw [hdecomp, hl]; linarith
    · rw [hdecomp]; linarith [hr1.2]
  · simp only [L1ResistanceCount.Counting.residual, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, sum_unit, sum_lap]; ring

end M313

open L1ResistanceCount.Counting in
theorem solution {n m : ℕ} (G : WeightedGraph n m) (hG : G.IsConnected)
    (lam : ℝ) (hlam : 1 / (n : ℝ) < lam) (hlam' : lam < 1 / 2) (s : Fin n)
    (x : Vector n) (ξ : ℝ) (hx : nonnegative x)
    (herror : ∀ v, |x v - obstaclePotential G lam s v| ≤ ξ)
    (hsmall : ξ ≤ lam / (12 * maximumDegree G)) :
    support (roundedPotential x ξ) ⊆ support (obstaclePotential G lam s) ∧
    (∀ v, |roundedPotential x ξ v - obstaclePotential G lam s v| ≤ 3 * ξ) ∧
    (∀ v, 0 ≤ residual G s (roundedPotential x ξ) v ∧
      residual G s (roundedPotential x ξ) v ≤ (3 / 2 : ℝ) * lam) ∧
    (∑ v, residual G s (roundedPotential x ξ) v) = 1 :=
  M313.main38 G hG lam hlam hlam' s x ξ hx herror hsmall
