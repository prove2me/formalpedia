-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:06:44.101039+00:00
-- url     : https://prove2.me/submissions/1b7a8a89-7ddc-4eba-bf7f-252aaf882f41

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

open MarkovMixing

section l42_transport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cost of a coupling. -/
theorem l42_W_le_cost {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : V → ℝ} {q : V × V → ℝ}
    (hq : IsCoupling μ ν q) :
    transportDist ρ μ ν ≤ ∑ p : V × V, ρ p.1 p.2 * q p := by
  unfold transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨q, hq, rfl⟩

theorem l42_W_nonneg {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) (μ ν : V → ℝ) :
    0 ≤ transportDist ρ μ ν := by
  unfold transportDist
  apply Real.sInf_nonneg
  rintro e ⟨q', hq', rfl⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)

/-- The product coupling. -/
theorem l42_prod_coupling {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

/-- Near-optimal couplings exist between distributions. -/
theorem l42_exists_coupling_lt (ρ : V → V → ℝ) {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      ∑ p : V × V, ρ p.1 p.2 * q p < transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      e = ∑ p : V × V, ρ p.1 p.2 * q p}).Nonempty :=
    ⟨_, _, l42_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨q, hq, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨q, hq, he⟩

/-- The diagonal coupling of a distribution with itself. -/
theorem l42_diag_coupling {μ : V → ℝ} (hμ : IsDist μ) :
    IsCoupling μ μ (fun p => if p.1 = p.2 then μ p.1 else 0) := by
  refine ⟨⟨fun p => by dsimp only; split_ifs <;> simp [hμ.1], ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa using hμ.2
  · intro x
    simp
  · intro y
    simp [eq_comm]

theorem l42_sum_diag (f : V × V → ℝ) (μ : V → ℝ) :
    ∑ p : V × V, f p * (if p.1 = p.2 then μ p.1 else 0) = ∑ x, f (x, x) * μ x := by
  rw [Fintype.sum_prod_type]
  simp

theorem l42_sum_diag' (f : V × V → ℝ) (μ : V → ℝ) :
    ∑ p : V × V, (if p.1 = p.2 then μ p.1 else 0) * f p = ∑ x, μ x * f (x, x) := by
  rw [Fintype.sum_prod_type]
  simp

theorem l42_vecMul_dist {μ : V → ℝ} {A : Matrix V V ℝ} (hμ : IsDist μ) (hA : IsStochastic A) :
    IsDist (Matrix.vecMul μ A) := by
  refine ⟨fun y => ?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hA.1 x y)
  · simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hA.2, hμ.2]


/-! ### Gluing two couplings along a common marginal -/

theorem l42_glue_left {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (x y : V) :
    ∑ z, q₁ (x, y) * q₂ (y, z) / lam y = q₁ (x, y) := by
  rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 y]
  by_cases hy : lam y = 0
  · have : q₁ (x, y) = 0 := by
      have hs := h₁.2.2 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁.1.1 (i, y))).1 hs x
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l42_glue_right {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (y z : V) :
    ∑ x, q₁ (x, y) * q₂ (y, z) / lam y = q₂ (y, z) := by
  rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 y]
  by_cases hy : lam y = 0
  · have : q₂ (y, z) = 0 := by
      have hs := h₂.2.1 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₂.1.1 (y, i))).1 hs z
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l42_glue_coupling {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    IsCoupling μ ν (fun p => ∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have hm1 : ∀ x, ∑ z, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = μ x := by
    intro x
    rw [Finset.sum_comm]
    simp only [l42_glue_left h₁ h₂]
    exact h₁.2.1 x
  have hm2 : ∀ z, ∑ x, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = ν z := by
    intro z
    rw [Finset.sum_comm]
    simp only [l42_glue_right h₁ h₂]
    exact h₂.2.2 z
  refine ⟨⟨fun p => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y), ?_⟩, hm1, hm2⟩
  rw [Fintype.sum_prod_type]
  simp only [hm1]
  rw [← h₁.1.2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (h₁.2.1 x).symm

theorem l42_three_sum_le {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    (r : V → V → V → ℝ) (hr0 : ∀ x y z, 0 ≤ r x y z) (a b : V → V → ℝ)
    (hL : ∀ x y, ∑ z, r x y z = a x y) (hR : ∀ y z, ∑ x, r x y z = b y z) :
    ∑ x, ∑ z, ρ x z * ∑ y, r x y z ≤
      ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
  calc ∑ x, ∑ z, ρ x z * ∑ y, r x y z
      = ∑ x, ∑ z, ∑ y, ρ x z * r x y z := by simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ z, ∑ y, (ρ x y * r x y z + ρ y z * r x y z) := by
        gcongr with x _ z _ y _
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hρ x y z) (hr0 x y z)
    _ = ∑ x, ∑ z, ∑ y, ρ x y * r x y z + ∑ x, ∑ z, ∑ y, ρ y z * r x y z := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, ∑ y, ∑ z, ρ x y * r x y z + ∑ y, ∑ z, ∑ x, ρ y z * r x y z := by
        congr 1
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm]
          exact Finset.sum_comm
    _ = ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
        simp only [← Finset.mul_sum, hL, hR]

theorem l42_glue_cost {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    ∑ p : V × V, ρ p.1 p.2 * (∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) ≤
      ∑ p : V × V, ρ p.1 p.2 * q₁ p + ∑ p : V × V, ρ p.1 p.2 * q₂ p := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have := l42_three_sum_le hρ (fun x y z => q₁ (x, y) * q₂ (y, z) / lam y)
    (fun x y z => div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y))
    (fun x y => q₁ (x, y)) (fun y z => q₂ (y, z)) (l42_glue_left h₁ h₂) (l42_glue_right h₁ h₂)
  simpa only [Fintype.sum_prod_type] using this

/-- Triangle inequality for the transportation distance. -/
theorem l42_W_triangle {ρ : V → V → ℝ} (hρ0 : ∀ a b, 0 ≤ ρ a b)
    (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {μ lam ν : V → ℝ} (hμ : IsDist μ) (hlam : IsDist lam)
    (hν : IsDist ν) :
    transportDist ρ μ ν ≤ transportDist ρ μ lam + transportDist ρ lam ν := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨q₁, h₁, c₁⟩ := l42_exists_coupling_lt ρ hμ hlam (half_pos hε)
  obtain ⟨q₂, h₂, c₂⟩ := l42_exists_coupling_lt ρ hlam hν (half_pos hε)
  calc transportDist ρ μ ν ≤ _ := l42_W_le_cost hρ0 (l42_glue_coupling h₁ h₂)
    _ ≤ _ := l42_glue_cost hρ h₁ h₂
    _ < _ := by linarith

/-! ### Mixing couplings of rows -/

theorem l42_mix_coupling {μ ν : V → ℝ} {π : V × V → ℝ} (hπ : IsCoupling μ ν π)
    {A B : Matrix V V ℝ} (q : V × V → V × V → ℝ) (hq : ∀ p, IsCoupling (A p.1) (B p.2) (q p)) :
    IsCoupling (Matrix.vecMul μ A) (Matrix.vecMul ν B) (fun s => ∑ p, π p * q p s) := by
  refine ⟨⟨fun s => Finset.sum_nonneg fun p _ => mul_nonneg (hπ.1.1 p) ((hq p).1.1 s), ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun p => (hq p).1.2, mul_one]
    exact hπ.1.2
  · intro a
    have h1 : ∀ p, ∑ y, q p (a, y) = A p.1 a := fun p => (hq p).2.1 a
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.vecMul, dotProduct, ← hπ.2.1, Finset.sum_mul]
  · intro b
    have h2 : ∀ p, ∑ x, q p (x, b) = B p.2 b := fun p => (hq p).2.2 b
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h2]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.vecMul, dotProduct, ← hπ.2.2, Finset.sum_mul]

/-- Convexity of the transportation distance along a coupling of the initial laws. -/
theorem l42_W_vecMul_le {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : V → ℝ}
    {π : V × V → ℝ} (hπ : IsCoupling μ ν π) {A B : Matrix V V ℝ} (hA : IsStochastic A)
    (hB : IsStochastic B) :
    transportDist ρ (Matrix.vecMul μ A) (Matrix.vecMul ν B) ≤
      ∑ p : V × V, π p * transportDist ρ (A p.1) (B p.2) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hex : ∀ p : V × V, ∃ q : V × V → ℝ, IsCoupling (A p.1) (B p.2) q ∧
      ∑ s : V × V, ρ s.1 s.2 * q s < transportDist ρ (A p.1) (B p.2) + ε :=
    fun p => l42_exists_coupling_lt ρ ⟨hA.1 p.1, hA.2 p.1⟩ ⟨hB.1 p.2, hB.2 p.2⟩ hε
  choose q hq hcost using hex
  calc transportDist ρ (Matrix.vecMul μ A) (Matrix.vecMul ν B)
      ≤ ∑ s : V × V, ρ s.1 s.2 * ∑ p, π p * q p s := l42_W_le_cost hρ (l42_mix_coupling hπ q hq)
    _ = ∑ p, π p * ∑ s : V × V, ρ s.1 s.2 * q p s := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ p, π p * (transportDist ρ (A p.1) (B p.2) + ε) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcost p).le (hπ.1.1 p)
    _ = ∑ p : V × V, π p * transportDist ρ (A p.1) (B p.2) + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.1.2, one_mul]

end l42_transport

section l42_path

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → V → ℝ}

theorem l42_walkLength_nil (x : V) :
    walkLength ℓ (SimpleGraph.Walk.nil : G.Walk x x) = 0 := by
  simp [walkLength]

theorem l42_walkLength_cons {x y z : V} (h : G.Adj x y) (w : G.Walk y z) :
    walkLength ℓ (SimpleGraph.Walk.cons h w) = ℓ x y + walkLength ℓ w := by
  simp [walkLength]

theorem l42_walkLength_append {x y z : V} (w₁ : G.Walk x y) (w₂ : G.Walk y z) :
    walkLength ℓ (w₁.append w₂) = walkLength ℓ w₁ + walkLength ℓ w₂ := by
  simp [walkLength, SimpleGraph.Walk.darts_append]

theorem l42_walkLength_nonneg (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) {x y : V} (w : G.Walk x y) :
    0 ≤ walkLength ℓ w := by
  induction w with
  | nil => simp [walkLength]
  | cons h w ih => rw [l42_walkLength_cons]; exact add_nonneg (hℓ _ _ h).le ih

theorem l42_pathMetric_nonneg (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) (x y : V) :
    0 ≤ pathMetric G ℓ x y := by
  apply Real.sInf_nonneg
  rintro r ⟨w, rfl⟩
  exact l42_walkLength_nonneg hℓ w

theorem l42_pathMetric_le_walk (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) {x y : V} (w : G.Walk x y) :
    pathMetric G ℓ x y ≤ walkLength ℓ w :=
  csInf_le ⟨0, by rintro r ⟨w, rfl⟩; exact l42_walkLength_nonneg hℓ w⟩ ⟨w, rfl⟩

theorem l42_pathMetric_self (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) (x : V) :
    pathMetric G ℓ x x = 0 :=
  le_antisymm (by simpa [l42_walkLength_nil] using
    l42_pathMetric_le_walk hℓ (SimpleGraph.Walk.nil : G.Walk x x)) (l42_pathMetric_nonneg hℓ x x)

theorem l42_pathMetric_le_adj (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) {x y : V} (h : G.Adj x y) :
    pathMetric G ℓ x y ≤ ℓ x y := by
  simpa [l42_walkLength_cons, l42_walkLength_nil] using
    l42_pathMetric_le_walk hℓ (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

/-- A lower bound valid for every walk is a lower bound for the path metric. -/
theorem l42_le_pathMetric (hconn : G.Connected) {x y : V} {c : ℝ}
    (h : ∀ w : G.Walk x y, c ≤ walkLength ℓ w) : c ≤ pathMetric G ℓ x y := by
  apply le_csInf
  · obtain ⟨w⟩ := hconn.preconnected x y
    exact ⟨_, w, rfl⟩
  · rintro r ⟨w, rfl⟩; exact h w

theorem l42_pathMetric_triangle (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) (hconn : G.Connected)
    (x y z : V) : pathMetric G ℓ x z ≤ pathMetric G ℓ x y + pathMetric G ℓ y z := by
  have h1 : ∀ w₁ : G.Walk x y, pathMetric G ℓ x z - walkLength ℓ w₁ ≤ pathMetric G ℓ y z := by
    intro w₁
    apply l42_le_pathMetric hconn
    intro w₂
    have := l42_pathMetric_le_walk hℓ (w₁.append w₂)
    rw [l42_walkLength_append] at this
    linarith
  have h2 : pathMetric G ℓ x z - pathMetric G ℓ y z ≤ pathMetric G ℓ x y := by
    apply l42_le_pathMetric hconn
    intro w₁
    have := h1 w₁
    linarith
  linarith

end l42_path

section l42_main

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → V → ℝ}

/-- Path coupling: contraction on edges extends to all pairs of states. -/
theorem l42_path_coupling (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) (hconn : G.Connected)
    {P : Matrix V V ℝ} (hP : IsStochastic P) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcontr : ∀ ξ ξ', G.Adj ξ ξ' →
      transportDist (pathMetric G ℓ) (P ξ) (P ξ') ≤ (1 - κ) * pathMetric G ℓ ξ ξ')
    (ξ ξ' : V) :
    transportDist (pathMetric G ℓ) (P ξ) (P ξ') ≤ (1 - κ) * pathMetric G ℓ ξ ξ' := by
  have hd0 : ∀ a b, 0 ≤ pathMetric G ℓ a b := l42_pathMetric_nonneg hℓ
  have hdt : ∀ a b c, pathMetric G ℓ a c ≤ pathMetric G ℓ a b + pathMetric G ℓ b c :=
    l42_pathMetric_triangle hℓ hconn
  have hrow : ∀ x, IsDist (P x) := fun x => ⟨hP.1 x, hP.2 x⟩
  have hwalk : ∀ {x y : V} (w : G.Walk x y),
      transportDist (pathMetric G ℓ) (P x) (P y) ≤ (1 - κ) * walkLength ℓ w := by
    intro x y w
    induction w with
    | nil =>
      rename_i a
      rw [l42_walkLength_nil, mul_zero]
      have := l42_W_le_cost hd0 (l42_diag_coupling (hrow a))
      rw [l42_sum_diag] at this
      simpa [l42_pathMetric_self hℓ] using this
    | cons h w ih =>
      rename_i a b c
      rw [l42_walkLength_cons]
      calc transportDist (pathMetric G ℓ) (P a) (P c)
          ≤ transportDist (pathMetric G ℓ) (P a) (P b) +
              transportDist (pathMetric G ℓ) (P b) (P c) :=
            l42_W_triangle hd0 hdt (hrow a) (hrow b) (hrow c)
        _ ≤ (1 - κ) * pathMetric G ℓ a b + (1 - κ) * walkLength ℓ w := add_le_add (hcontr _ _ h) ih
        _ ≤ (1 - κ) * ℓ a b + (1 - κ) * walkLength ℓ w :=
            add_le_add_left (mul_le_mul_of_nonneg_left (l42_pathMetric_le_adj hℓ h)
              (by linarith)) _
        _ = (1 - κ) * (ℓ a b + walkLength ℓ w) := by ring
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨w⟩ := hconn.preconnected ξ ξ'
  have hne : {r : ℝ | ∃ w : G.Walk ξ ξ', r = walkLength ℓ w}.Nonempty := ⟨_, w, rfl⟩
  obtain ⟨r, ⟨w', rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (pathMetric G ℓ ξ ξ') hε)
  calc transportDist (pathMetric G ℓ) (P ξ) (P ξ') ≤ (1 - κ) * walkLength ℓ w' := hwalk w'
    _ ≤ (1 - κ) * (pathMetric G ℓ ξ ξ' + ε) := mul_le_mul_of_nonneg_left hr.le (by linarith)
    _ ≤ (1 - κ) * pathMetric G ℓ ξ ξ' + ε := by nlinarith

/-- One step of `P` contracts the transportation distance by `1 - κ`. -/
theorem l42_W_contract (hℓ : ∀ a b, G.Adj a b → 0 < ℓ a b) (hconn : G.Connected)
    {P : Matrix V V ℝ} (hP : IsStochastic P) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcontr : ∀ ξ ξ', G.Adj ξ ξ' →
      transportDist (pathMetric G ℓ) (P ξ) (P ξ') ≤ (1 - κ) * pathMetric G ℓ ξ ξ')
    {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    transportDist (pathMetric G ℓ) (Matrix.vecMul μ P) (Matrix.vecMul ν P) ≤
      (1 - κ) * transportDist (pathMetric G ℓ) μ ν := by
  have hd0 : ∀ a b, 0 ≤ pathMetric G ℓ a b := l42_pathMetric_nonneg hℓ
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨π, hπ, hc⟩ := l42_exists_coupling_lt (pathMetric G ℓ) hμ hν hε
  calc transportDist (pathMetric G ℓ) (Matrix.vecMul μ P) (Matrix.vecMul ν P)
      ≤ ∑ p : V × V, π p * transportDist (pathMetric G ℓ) (P p.1) (P p.2) :=
        l42_W_vecMul_le hd0 hπ hP hP
    _ ≤ ∑ p : V × V, π p * ((1 - κ) * pathMetric G ℓ p.1 p.2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (l42_path_coupling hℓ hconn hP hκ0 hκ1 hcontr p.1 p.2) (hπ.1.1 p)
    _ = (1 - κ) * ∑ p : V × V, pathMetric G ℓ p.1 p.2 * π p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (1 - κ) * (transportDist (pathMetric G ℓ) μ ν + ε) :=
        mul_le_mul_of_nonneg_left hc.le (by linarith)
    _ ≤ (1 - κ) * transportDist (pathMetric G ℓ) μ ν + ε := by nlinarith

end l42_main

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Gs : SimpleGraph Ω)
    (hconn : Gs.Connected) (ℓ : Ω → Ω → ℝ) (hℓ : ∀ a b, Gs.Adj a b → 0 < ℓ a b)
    (hℓs : ∀ a b, Gs.Adj a b → ℓ a b = ℓ b a) (P Q : Matrix Ω Ω ℝ)
    (hP : MarkovMixing.IsStochastic P) (hQ : MarkovMixing.IsStochastic Q) (νP νQ : Ω → ℝ)
    (hνP : MarkovMixing.IsStationary P νP) (hνQ : MarkovMixing.IsStationary Q νQ) (κ C : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C)
    (hcontr : ∀ ξ ξ', Gs.Adj ξ ξ' →
      MarkovMixing.transportDist (MarkovMixing.pathMetric Gs ℓ) (P ξ) (P ξ') ≤
        (1 - κ) * MarkovMixing.pathMetric Gs ℓ ξ ξ')
    (hclose : ∑ ξ, νQ ξ * MarkovMixing.transportDist (MarkovMixing.pathMetric Gs ℓ) (P ξ) (Q ξ)
      ≤ C) :
    MarkovMixing.transportDist (MarkovMixing.pathMetric Gs ℓ) νP νQ ≤ C / κ := by
  have hd0 : ∀ a b, 0 ≤ MarkovMixing.pathMetric Gs ℓ a b := l42_pathMetric_nonneg hℓ
  have hdt : ∀ a b c, MarkovMixing.pathMetric Gs ℓ a c ≤
      MarkovMixing.pathMetric Gs ℓ a b + MarkovMixing.pathMetric Gs ℓ b c :=
    l42_pathMetric_triangle hℓ hconn
  -- one step of `P` from both stationary laws
  have h1 := l42_W_contract hℓ hconn hP hκ.le hκ1 hcontr hνP.1 hνQ.1
  -- `P` versus `Q` from `νQ`, via the diagonal coupling of `νQ` with itself
  have h2 : MarkovMixing.transportDist (MarkovMixing.pathMetric Gs ℓ)
      (Matrix.vecMul νQ P) (Matrix.vecMul νQ Q) ≤ C := by
    calc _ ≤ _ := l42_W_vecMul_le hd0 (l42_diag_coupling hνQ.1) hP hQ
      _ = ∑ ξ, νQ ξ * MarkovMixing.transportDist (MarkovMixing.pathMetric Gs ℓ) (P ξ) (Q ξ) :=
          l42_sum_diag' _ _
      _ ≤ C := hclose
  have h3 := l42_W_triangle hd0 hdt (l42_vecMul_dist hνP.1 hP) (l42_vecMul_dist hνQ.1 hP)
    (l42_vecMul_dist hνQ.1 hQ)
  rw [hνP.2] at h1 h3
  rw [hνQ.2] at h2 h3
  rw [le_div_iff₀ hκ]
  nlinarith
