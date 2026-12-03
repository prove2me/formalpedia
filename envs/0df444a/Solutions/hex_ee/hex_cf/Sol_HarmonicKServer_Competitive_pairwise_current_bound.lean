-- Prove2me | solution 1 for HarmonicKServer.Competitive.pairwise_current_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:19.322986+00:00
-- url     : https://prove2.me/submissions/0eed31cb-288c-4032-abab-60d6b82b5f75

import Definitions.hex_eb.hex_b2.Def_HarmonicKServer_Competitive_Electrical


namespace HarmonicKServer.Competitive

open scoped BigOperators

/-- For an antisymmetric flow, each unordered edge contributes twice to the
sum over all ordered pairs. The diagonal vanishes because its distance is zero;
no separate diagonal or divergence hypothesis is required. -/
theorem double_sum_eq_twice_flowEnergy
    {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F : Flow k)
    (hskew : ∀ i j, F i j = -F j i) :
    (∑ i, ∑ j, dist (Y i) (Y j) * (F i j)^2) =
      2 * flowEnergy Y F := by
  classical
  let q : Fin k → Fin k → ℝ :=
    fun i j => dist (Y i) (Y j) * (F i j)^2
  have hsymm (i j : Fin k) : q i j = q j i := by
    dsimp [q]
    rw [dist_comm, hskew i j, neg_sq]
  have hdiag (i : Fin k) : q i i = 0 := by
    simp [q]
  have hsplit (i j : Fin k) :
      q i j = (if i < j then q i j else 0) +
        (if j < i then q j i else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [if_pos hij, if_neg (not_lt_of_ge (le_of_lt hij)), add_zero]
    · simp [hdiag]
    · simpa only [if_neg (not_lt_of_ge (le_of_lt hji)), if_pos hji, zero_add]
        using hsymm i j
  calc
    (∑ i, ∑ j, dist (Y i) (Y j) * (F i j)^2) =
        ∑ i, ∑ j, ((if i < j then q i j else 0) +
          (if j < i then q j i else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hsplit i j
    _ = (∑ i, ∑ j, if i < j then q i j else 0) +
        (∑ i, ∑ j, if j < i then q j i else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = flowEnergy Y F + flowEnergy Y F := by
      congr 1
      exact Finset.sum_comm
    _ = 2 * flowEnergy Y F := (two_mul _).symm

end HarmonicKServer.Competitive


namespace HarmonicKServer.Competitive
open scoped BigOperators

private noncomputable def fullEnergy {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F : Flow k) : ℝ :=
  ∑ i, ∑ j, dist (Y i) (Y j) * (F i j)^2

private noncomputable def crossEnergy {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F C : Flow k) : ℝ :=
  ∑ i, ∑ j, dist (Y i) (Y j) * F i j * C i j

private lemma fullEnergy_nonneg {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F : Flow k) : 0 ≤ fullEnergy Y F := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg dist_nonneg (sq_nonneg _)))

private lemma triangular_energy_nonneg {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F : Flow k) : 0 ≤ flowEnergy Y F := by
  unfold flowEnergy
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact mul_nonneg dist_nonneg (sq_nonneg _)
  · exact le_rfl

private lemma fullEnergy_le_of_minimizing {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) {a : Vector k} {F G : Flow k}
    (hF : Minimizing Y a F) (hG : Feasible a G) :
    fullEnergy Y F ≤ fullEnergy Y G := by
  have hb : BddBelow {c : ℝ | ∃ H : Flow k, Feasible a H ∧ flowEnergy Y H = c} := by
    refine ⟨0, ?_⟩
    rintro c ⟨H, _, rfl⟩
    exact triangular_energy_nonneg Y H
  have hle : energy Y a ≤ flowEnergy Y G := csInf_le hb ⟨G, hG, rfl⟩
  rw [← hF.2] at hle
  change (∑ i, ∑ j, dist (Y i) (Y j) * (F i j)^2) ≤
    ∑ i, ∑ j, dist (Y i) (Y j) * (G i j)^2
  rw [double_sum_eq_twice_flowEnergy Y F hF.1.2.1,
    double_sum_eq_twice_flowEnergy Y G hG.2.1]
  linarith

private lemma linear_coefficient_zero (A B : ℝ) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ A * t^2 + B * t) : B = 0 := by
  have hd : A + 1 ≠ 0 := by linarith
  have ht := h (-B / (A + 1))
  have hm := mul_nonneg ht (sq_nonneg (A + 1))
  have he : (A * (-B / (A + 1))^2 + B * (-B / (A + 1))) * (A + 1)^2 =
      -(B^2) := by
    field_simp [hd]
    ring
  rw [he] at hm
  have hs : B^2 = 0 := by linarith only [hm, sq_nonneg B]
  exact sq_eq_zero_iff.mp hs

private lemma fullEnergy_add_smul {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F C : Flow k) (t : ℝ) :
    fullEnergy Y (fun i j => F i j + t * C i j) =
      fullEnergy Y F + (2 * crossEnergy Y F C) * t + fullEnergy Y C * t^2 := by
  have hpt : ∀ i j, dist (Y i) (Y j) * (F i j + t * C i j)^2 =
      dist (Y i) (Y j) * (F i j)^2 +
      (2 * t) * (dist (Y i) (Y j) * F i j * C i j) +
      t^2 * (dist (Y i) (Y j) * (C i j)^2) := by
    intro i j
    ring
  unfold fullEnergy crossEnergy
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma crossEnergy_eq_zero_of_minimizing {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) {a : Vector k} {F C : Flow k}
    (hF : Minimizing Y a F) (hC : Feasible (fun _ => 0) C) :
    crossEnergy Y F C = 0 := by
  have hpoly : ∀ t : ℝ, 0 ≤ fullEnergy Y C * t^2 + (2 * crossEnergy Y F C) * t := by
    intro t
    have hpert : Feasible a (fun i j => F i j + t * C i j) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [hF.1.1 i, hC.1 i, mul_zero, add_zero]
      · intro i j
        change F i j + t * C i j = -(F j i + t * C j i)
        rw [hF.1.2.1 i j, hC.2.1 i j]
        ring
      · intro i
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hF.1.2.2 i, hC.2.2 i,
          mul_zero, add_zero]
    have hle := fullEnergy_le_of_minimizing Y hF hpert
    rw [fullEnergy_add_smul] at hle
    linarith
  have hz := linear_coefficient_zero (fullEnergy Y C) (2 * crossEnergy Y F C)
    (fullEnergy_nonneg Y C) hpoly
  linarith

private def triangleCirculation {k : ℕ} (i j s : Fin k) : Flow k := fun u v =>
  (unit i u * unit j v - unit j u * unit i v) +
  (unit j u * unit s v - unit s u * unit j v) +
  (unit s u * unit i v - unit i u * unit s v)

private lemma triangleCirculation_feasible {k : ℕ} (i j s : Fin k) :
    Feasible (fun _ => 0) (triangleCirculation i j s) := by
  have hunit : ∀ a : Fin k, ∑ u : Fin k, unit a u = 1 := by
    intro a
    simp [unit]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    dsimp only [triangleCirculation]
    ring
  · intro u v
    dsimp only [triangleCirculation]
    ring
  · intro u
    dsimp only [triangleCirculation]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hunit, mul_one]
    ring

private lemma unit_pair_sum {k : ℕ} (f : Flow k) (a b : Fin k) :
    (∑ u : Fin k, ∑ v : Fin k, f u v * unit a u * unit b v) = f a b := by
  simp [unit, mul_ite]

private lemma crossEnergy_triangle {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (F : Flow k) (hskew : ∀ i j, F i j = -F j i)
    (i j s : Fin k) :
    crossEnergy Y F (triangleCirculation i j s) =
      2 * (dist (Y i) (Y j) * F i j - dist (Y i) (Y s) * F i s +
        dist (Y j) (Y s) * F j s) := by
  unfold crossEnergy triangleCirculation
  simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, unit_pair_sum]
  rw [hskew j i, hskew s j, hskew s i, dist_comm (Y j) (Y i),
    dist_comm (Y s) (Y j), dist_comm (Y s) (Y i)]
  ring

/-- A minimum-energy flow has vanishing voltage drop around every triangle. -/
private lemma cycle_eq_of_minimizing {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) {a : Vector k} {F : Flow k}
    (hF : Minimizing Y a F) (i j s : Fin k) :
    dist (Y i) (Y j) * F i j =
      dist (Y i) (Y s) * F i s - dist (Y j) (Y s) * F j s := by
  have hz := crossEnergy_eq_zero_of_minimizing Y hF (triangleCirculation_feasible i j s)
  rw [crossEnergy_triangle Y F hF.1.2.1 i j s] at hz
  linarith

/-- Fixing a reference label gives a potential for every minimum-energy flow. -/
private lemma ohm_of_minimizing {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) {a : Vector k} {F : Flow k}
    (hF : Minimizing Y a F) (s : Fin k) :
    Ohm Y F (fun i => dist (Y i) (Y s) * F i s) := by
  intro i j _
  exact cycle_eq_of_minimizing Y hF i j s

end HarmonicKServer.Competitive


namespace HarmonicKServer.Competitive

lemma triangle_quadratic_nonneg (a b d x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b + d) (hba : b ≤ a + d) (hd : d ≤ a + b) :
    0 ≤ a * x ^ 2 + b * y ^ 2 + (d - a - b) * x * y := by
  by_cases hxy : 0 ≤ x * y
  · rcases le_total a b with hab' | hba'
    · have h1 := mul_nonneg ha (sq_nonneg (x - y))
      have h2 := mul_nonneg (sub_nonneg.mpr hab') (sq_nonneg y)
      have h3 := mul_nonneg (show 0 ≤ d + a - b by linarith) hxy
      nlinarith only [h1, h2, h3]
    · have h1 := mul_nonneg hb (sq_nonneg (x - y))
      have h2 := mul_nonneg (sub_nonneg.mpr hba') (sq_nonneg x)
      have h3 := mul_nonneg (show 0 ≤ d + b - a by linarith) hxy
      nlinarith only [h1, h2, h3]
  · have hxy' : x * y ≤ 0 := le_of_not_ge hxy
    have h1 := mul_nonneg ha (sq_nonneg x)
    have h2 := mul_nonneg hb (sq_nonneg y)
    have h3 := mul_nonneg_of_nonpos_of_nonpos
      (show d - a - b ≤ 0 by linarith) hxy'
    nlinarith only [h1, h2, h3]

lemma current_product_nonneg_of_cycle (a b d x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdpos : 0 < d)
    (hab : a ≤ b + d) (hba : b ≤ a + d) (hd : d ≤ a + b)
    (hcycle : d * z = a * x - b * y) :
    0 ≤ z * (x - y) + x * y := by
  have hquad := triangle_quadratic_nonneg a b d x y ha hb hab hba hd
  have hid : d * (z * (x - y) + x * y) =
      a * x ^ 2 + b * y ^ 2 + (d - a - b) * x * y := by
    calc
      d * (z * (x - y) + x * y) = (d * z) * (x - y) + d * x * y := by ring
      _ = (a * x - b * y) * (x - y) + d * x * y := by rw [hcycle]
      _ = a * x ^ 2 + b * y ^ 2 + (d - a - b) * x * y := by ring
  by_contra hn
  have hn' : z * (x - y) + x * y < 0 := lt_of_not_ge hn
  have hneg := mul_neg_of_pos_of_neg hdpos hn'
  linarith

lemma pairwise_current_bound_of_ohm {k : ℕ} {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (hY : Function.Injective Y)
    (F : Flow k) (h : Vector k) (hOhm : Ohm Y F h)
    (i j s : Fin k) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) :
    F i j * (F i s - F j s) ≥ -F i s * F j s := by
  have hdpos : 0 < dist (Y i) (Y j) := dist_pos.mpr (hY.ne hij)
  have hcycle : dist (Y i) (Y j) * F i j =
      dist (Y i) (Y s) * F i s - dist (Y j) (Y s) * F j s := by
    have h1 := hOhm i j hij
    have h2 := hOhm i s his
    have h3 := hOhm j s hjs
    linarith
  have h1 : dist (Y i) (Y s) ≤ dist (Y j) (Y s) + dist (Y i) (Y j) := by
    simpa only [add_comm] using dist_triangle (Y i) (Y j) (Y s)
  have h2 : dist (Y j) (Y s) ≤ dist (Y i) (Y s) + dist (Y i) (Y j) := by
    simpa only [dist_comm (Y j) (Y i), add_comm] using
      dist_triangle (Y j) (Y i) (Y s)
  have h3 : dist (Y i) (Y j) ≤ dist (Y i) (Y s) + dist (Y j) (Y s) := by
    simpa only [dist_comm (Y s) (Y j)] using dist_triangle (Y i) (Y s) (Y j)
  have hnonneg := current_product_nonneg_of_cycle
    (dist (Y i) (Y s)) (dist (Y j) (Y s)) (dist (Y i) (Y j))
    (F i s) (F j s) (F i j) dist_nonneg dist_nonneg hdpos h1 h2 h3 hcycle
  linarith

end HarmonicKServer.Competitive

open HarmonicKServer.Competitive in
theorem solution {k : ℕ} (hk : 2 ≤ k) {V : Type*} [MetricSpace V]
    (Y : KServer.Config k V) (hY : Function.Injective Y)
    (q : Fin k → ℕ) (hq : Occupancy q) (s : Fin k) (F : Flow k)
    (hF : Minimizing Y (commonExcess q s) F)
    (i j : Fin k) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) :
    F i j * (F i s - F j s) ≥ -F i s * F j s := by
  apply pairwise_current_bound_of_ohm Y hY F
    (fun u => dist (Y u) (Y s) * F u s)
    (ohm_of_minimizing Y hF s) i j s hij his hjs
