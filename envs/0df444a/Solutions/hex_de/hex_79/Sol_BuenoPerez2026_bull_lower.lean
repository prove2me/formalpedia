-- Prove2me | solution 1 for BuenoPerez2026.bull_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T05:29:36.237539+00:00
-- url     : https://prove2.me/submissions/da399c68-56e4-492a-b252-93a56176ebaf

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace BuenoPerez2026

open Matrix

/-! ## The number `τ_n` (Section 3) -/

lemma sq_disc (n : ℕ) : Real.sqrt (((n : ℝ) - 2) ^ 2 + 4) ^ 2 = ((n : ℝ) - 2) ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

lemma disc_gt (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) - 2 < Real.sqrt (((n : ℝ) - 2) ^ 2 + 4) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℝ) - 2 = Real.sqrt (((n : ℝ) - 2) ^ 2) by
    rw [Real.sqrt_sq (by linarith)]]
  exact Real.sqrt_lt_sqrt (by positivity) (by
    rw [Real.sq_sqrt (by positivity)]; linarith)

lemma disc_lt (n : ℕ) (hn : 4 ≤ n) : Real.sqrt (((n : ℝ) - 2) ^ 2 + 4) < (n : ℝ) - 1 := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℝ) - 1 = Real.sqrt (((n : ℝ) - 1) ^ 2) by
    rw [Real.sqrt_sq (by linarith)]]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- `τ_n` is a root of `p_n(t) = t² - n t + n - 2`. -/
theorem tau_root (n : ℕ) : tau n ^ 2 - n * tau n + n - 2 = 0 := by
  have h := sq_disc n
  unfold tau
  nlinarith [h]

/-- `τ_n (n - τ_n) = n - 2`, as used in the final step of the proof. -/
theorem tau_mul (n : ℕ) : tau n * (n - tau n) = n - 2 := by
  have h := tau_root n
  nlinarith [h]

/-- For `n ≥ 4`, `τ_n ∈ (0, 1)` and `n - τ_n ∈ (n - 1, n)`. -/
theorem tau_mem (n : ℕ) (hn : 4 ≤ n) :
    0 < tau n ∧ tau n < 1 ∧ (n : ℝ) - 1 < n - tau n ∧ (n : ℝ) - tau n < n := by
  have h1 := disc_gt n (by omega)
  have h2 := disc_lt n hn
  unfold tau
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The discriminant `(n - 2)² + 4` lies strictly between consecutive squares, so it is not a
perfect square, for `n ≥ 4`. -/
theorem disc_not_square (n : ℕ) (hn : 4 ≤ n) :
    (n - 2) ^ 2 < (n - 2) ^ 2 + 4 ∧ (n - 2) ^ 2 + 4 < (n - 1) ^ 2 ∧
      ¬IsSquare ((n - 2) ^ 2 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 2 = m + 2 := by omega
  have e2 : m + 4 - 1 = m + 3 := by omega
  rw [e1, e2]
  refine ⟨by omega, by nlinarith, ?_⟩
  rintro ⟨r, hr⟩
  have hlo : m + 2 < r := by
    by_contra h
    have h : r ≤ m + 2 := Nat.le_of_not_lt h
    have : r * r ≤ (m + 2) * (m + 2) := Nat.mul_le_mul h h
    nlinarith
  have hhi : r < m + 3 := by
    by_contra h
    have h : m + 3 ≤ r := Nat.le_of_not_lt h
    have : (m + 3) * (m + 3) ≤ r * r := Nat.mul_le_mul h h
    nlinarith
  omega

/-- `τ_n` is irrational for `n ≥ 4`, so `p_n` is irreducible over `ℚ`. -/
theorem tau_irrational (n : ℕ) (hn : 4 ≤ n) : Irrational (tau n) := by
  have hcast : ((n : ℝ) - 2) ^ 2 + 4 = (((n - 2) ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast [show 2 ≤ n by omega]
    ring
  have hs : Irrational (Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)) := by
    rw [hcast, irrational_sqrt_natCast_iff]
    exact (disc_not_square n hn).2.2
  have h1 : Irrational ((n : ℝ) - Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)) := by
    have := hs.natCast_sub n
    exact this
  unfold tau
  exact h1.div_natCast (by norm_num)

/-- `τ_4 = 2 - √2`, the algebraic connectivity of the path `P₄`. -/
theorem tau_four : tau 4 = 2 - Real.sqrt 2 := by
  unfold tau
  have h : Real.sqrt (((4 : ℕ) : ℝ) - 2) ^ 2 = Real.sqrt 4 := by norm_num
  have h8 : Real.sqrt ((((4 : ℕ) : ℝ) - 2) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    rw [show (((4 : ℕ) : ℝ) - 2) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  push_cast
  ring

/-- `τ_n` is strictly increasing in `n ≥ 4`. -/
theorem tau_strictMono (n : ℕ) (hn : 4 ≤ n) : tau n < tau (n + 1) := by
  have h1 := disc_gt n (by omega)
  have h2 := disc_lt n hn
  have h3 := disc_gt (n + 1) (by omega)
  have q1 := sq_disc n
  have q2 := sq_disc (n + 1)
  unfold tau
  push_cast at *
  set s := Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)
  set t := Real.sqrt (((n : ℝ) + 1 - 2) ^ 2 + 4)
  have h4 : (n : ℝ) ≥ 4 := by exact_mod_cast hn
  nlinarith

/-- Asymptotics: `τ_n = 1 - 1/n + O(n⁻²)`, with the explicit bound `|τ_n - (1 - 1/n)| ≤ 4/n²`
for `n ≥ 4`. -/
theorem tau_asymp (n : ℕ) (hn : 4 ≤ n) :
    |tau n - (1 - 1 / (n : ℝ))| ≤ 4 / (n : ℝ) ^ 2 := by
  have h1 := disc_gt n (by omega)
  have h2 := disc_lt n hn
  have q := sq_disc n
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)
  have hn0 : (0 : ℝ) < n := by linarith
  have key : tau n - (1 - 1 / (n : ℝ)) = 1 / n - 2 / (s + n - 2) := by
    unfold tau
    have hpos : 0 < s + n - 2 := by linarith
    field_simp
    nlinarith
  have hpos : 0 < s + n - 2 := by linarith
  have e_gt : 1 / (n : ℝ) < 2 / (s + n - 2) := by
    rw [div_lt_div_iff₀ hn0 hpos]
    linarith
  have e_le : 2 / (s + n - 2) ≤ 1 / (n : ℝ) + 4 / (n : ℝ) ^ 2 := by
    rw [show 1 / (n : ℝ) + 4 / (n : ℝ) ^ 2 = (n + 4) / (n : ℝ) ^ 2 by field_simp,
      div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have h0 : (0 : ℝ) ≤ 4 / (n : ℝ) ^ 2 := by positivity
  rw [key, abs_le]
  constructor <;> linarith

/-! ## Laplacians of a graph and its complement (identity (2.1)) -/

/-- Identity (2.1): `L_G + L_Ḡ = n I - J`, with `J` the all-ones matrix. -/
theorem lap_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hc := SimpleGraph.degree_compl G i
    have hle : G.degree i ≤ n - 1 := by
      have := G.degree_lt_card_verts i
      simp only [Fintype.card_fin] at this
      omega
    simp only [if_true, SimpleGraph.irrefl, if_false, sub_zero, mul_one]
    rw [hc]
    simp only [Fintype.card_fin]
    have hn : 1 ≤ n := by
      have := G.degree_lt_card_verts i
      simp only [Fintype.card_fin] at this
      omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn]
    push_cast
    ring
  · simp only [hij, if_false, SimpleGraph.compl_adj, ne_eq, not_false_eq_true, true_and,
      mul_zero]
    by_cases h : G.Adj i j <;> simp [h]

/-- On vectors orthogonal to `1`, `xᵀ L_Ḡ x = n ‖x‖² - xᵀ L_G x`. -/
theorem quad_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ x) = n * (x ⬝ᵥ x) - x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have h := lap_add_compl G
  have hc : Gᶜ.lapMatrix ℝ = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ))) - G.lapMatrix ℝ := by
    rw [← h]; abel
  have hJ : (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x =
      fun _ => ∑ i, x i := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hc, Matrix.sub_mulVec, Matrix.sub_mulVec, hJ, hx, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul]
  simp [dotProduct]

/-- `K_G = L_G L_Ḡ = n L_G - L_G²` (Section 3). -/
theorem lap_mul_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * Gᶜ.lapMatrix ℝ = (n : ℝ) • G.lapMatrix ℝ - G.lapMatrix ℝ * G.lapMatrix ℝ := by
  have h := lap_add_compl G
  have hc : Gᶜ.lapMatrix ℝ = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ))) - G.lapMatrix ℝ := by
    rw [← h]; abel
  have hLJ : G.lapMatrix ℝ * (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext i j
    have := congrFun (SimpleGraph.lapMatrix_mulVec_const_eq_zero (R := ℝ) G) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [hc, Matrix.mul_sub, Matrix.mul_sub, hLJ, Matrix.mul_smul, Matrix.mul_one]
  abel

/-! ## The Rayleigh-quotient form of `λ₂` -/

lemma quad_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x, Matrix.toLinearMap₂'_apply']

lemma quad_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [quad_eq]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> positivity

lemma algConn_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    algConn G = sInf ((fun x : Fin n → ℝ => (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : Fin n → ℝ | x ≠ 0 ∧ ∑ i, x i = 0}) := by
  unfold algConn
  congr!

lemma algConn_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ)
    (hx0 : x ≠ 0) (hx : ∑ i, x i = 0) :
    algConn G ≤ (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) := by
  rw [algConn_eq]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    exact div_nonneg (quad_nonneg G y) (dotProduct_self_star_nonneg y)
  · exact ⟨x, ⟨hx0, hx⟩, rfl⟩

lemma le_algConn {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (h : ∀ x : Fin n → ℝ, x ≠ 0 → ∑ i, x i = 0 →
      c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :
    c ≤ algConn G := by
  rw [algConn_eq]
  apply le_csInf
  · refine ⟨_, ⟨Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1, ⟨?_, ?_⟩, rfl⟩⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp at this
    · simp [Finset.sum_sub_distrib]
  · rintro r ⟨y, ⟨hy0, hy⟩, rfl⟩
    have hpos : 0 < y ⬝ᵥ y := by
      rcases (dotProduct_self_star_nonneg y).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (dotProduct_self_eq_zero.mp h'.symm) hy0
    rw [le_div_iff₀ hpos]
    exact h y hy0 hy

/-! ## Generalized bulls (Proposition 4.1, part 1) -/

section Bull

variable {n : ℕ} {G : SimpleGraph (Fin n)} {u a b v : Fin n}

lemma bull_ne (hB : IsGenBull G u a b v) :
    u ≠ a ∧ u ≠ b ∧ u ≠ v ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v := by
  obtain ⟨hnd, -⟩ := hB
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true] at hnd
  tauto

/-- The complement of a generalized bull on `u - a - b - v` is a generalized bull on the path
`a - v - u - b` (inner and outer vertices exchanged, `H` replaced by its complement). -/
theorem bull_compl (hB : IsGenBull G u a b v) : IsGenBull Gᶜ a v u b := by
  obtain ⟨hua', hub', huv', hab', hav', hbv'⟩ := bull_ne hB
  obtain ⟨-, hua, hab, hbv, nub, nuv, nav, hw⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hav', hua'.symm, hab', huv'.symm, hbv'.symm, hub']
  · exact (SimpleGraph.compl_adj G a v).2 ⟨hav', nav⟩
  · exact (SimpleGraph.compl_adj G v u).2 ⟨huv'.symm, fun h => nuv h.symm⟩
  · exact (SimpleGraph.compl_adj G u b).2 ⟨hub', nub⟩
  · simp [SimpleGraph.compl_adj, hua.symm]
  · simp [SimpleGraph.compl_adj, hab]
  · simp [SimpleGraph.compl_adj, hbv.symm]
  · intro w h1 h2 h3 h4
    obtain ⟨wa, wb, wu, wv⟩ := hw w h3 h1 h4 h2
    simp only [SimpleGraph.compl_adj, ne_eq]
    exact ⟨⟨h2, wv⟩, ⟨h3, wu⟩, fun h => h.2 wa, fun h => h.2 wb⟩

/-- The vertices other than `u, a, b, v`. -/
def rest (u a b v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ u ∧ w ≠ a ∧ w ≠ b ∧ w ≠ v)

lemma mem_rest {w : Fin n} : w ∈ rest u a b v ↔ w ≠ u ∧ w ≠ a ∧ w ≠ b ∧ w ≠ v := by
  simp [rest]

lemma univ_split :
    (Finset.univ : Finset (Fin n)) = insert u (insert a (insert b (insert v (rest u a b v)))) := by
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, mem_rest, true_iff]
  tauto

lemma sum_split (hB : IsGenBull G u a b v) (f : Fin n → ℝ) :
    ∑ i, f i = f u + f a + f b + f v + ∑ w ∈ rest u a b v, f w := by
  obtain ⟨hua', hub', huv', hab', hav', hbv'⟩ := bull_ne hB
  rw [univ_split (u := u) (a := a) (b := b) (v := v), Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp [mem_rest]
  · simp [mem_rest, hbv']
  · simp [mem_rest, hab', hav']
  · simp [mem_rest, hua', hub', huv']

lemma card_rest (hB : IsGenBull G u a b v) : n = (rest u a b v).card + 4 := by
  obtain ⟨hua', hub', huv', hab', hav', hbv'⟩ := bull_ne hB
  have h := congrArg Finset.card (univ_split (u := u) (a := a) (b := b) (v := v))
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem] at h
  · omega
  · simp [mem_rest]
  · simp [mem_rest, hbv']
  · simp [mem_rest, hab', hav']
  · simp [mem_rest, hua', hub', huv']

end Bull

/-! ### The quotient inequality behind `λ₂(bull) ≥ τ_n` -/

/-- After averaging over the vertices of `H` (mean `c`, excess `r ≥ 0` of the sum of
squares), the Rayleigh bound for a generalized bull reduces to this inequality in the five
values `x_u, x_a, x_b, x_v, c`. Here `m = n - 4` and `t = τ_n`. -/
lemma bull_ineq (m t u a b v c r : ℝ) (hm : 0 ≤ m) (ht1 : t < 1)
    (hg1 : t ^ 2 - (m + 4) * t + (m + 4) - 2 = 0) (hg2 : u + a + b + v + m * c = 0)
    (hr : 0 ≤ r) :
    t * (u ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + (m * c ^ 2 + r)) ≤
      (u - a) ^ 2 + (a - b) ^ 2 + (b - v) ^ 2 + 2 * (m * c ^ 2 + r) - 2 * (a + b) * (m * c) +
        m * (a ^ 2 + b ^ 2) := by
  set W := 2 * ((u + v) / 2) ^ 2 + 2 * ((a + b) / 2) ^ 2 + m * c ^ 2 with hW
  set P4 := 2 * ((u + v) / 2 - (a + b) / 2) ^ 2 + 2 * m * (c - (a + b) / 2) ^ 2 - W with hP4
  have hP4nn : 0 ≤ P4 := by
    rcases hm.lt_or_eq with hm' | hm'
    · have hD : m * P4 = (2 * ((u + v) / 2) + (m + 2) * ((a + b) / 2)) ^ 2 +
          ((m + 2) ^ 2 - 4) * ((a + b) / 2) ^ 2 +
          (-2 * a * m - a - 2 * b * m - b + c * m - u - v) * (u + a + b + v + m * c) := by
        rw [hP4, hW]; ring
      rw [hg2, mul_zero, add_zero] at hD
      have h1 : 0 ≤ (m + 2) ^ 2 - 4 := by nlinarith
      have h2 : 0 ≤ m * P4 := by rw [hD]; positivity
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) hm'
    · subst hm'
      have h' : u + v = -(a + b) := by linarith
      have : P4 = (a + b) ^ 2 := by rw [hP4, hW, h']; ring
      rw [this]; positivity
  have hE : (u - a) ^ 2 + (a - b) ^ 2 + (b - v) ^ 2 + 2 * (m * c ^ 2 + r) -
      2 * (a + b) * (m * c) + m * (a ^ 2 + b ^ 2) -
      t * (u ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + (m * c ^ 2 + r)) =
      (2 - t) * r + 2 * (1 - t) * ((u - v) / 2 - (m + 4 - 1 - t) * ((a - b) / 2)) ^ 2 +
        (1 - t) * W + P4 := by
    rw [hP4, hW]
    linear_combination ((a - b) * (-a * m + a * t - 3 * a + b * m - b * t + 3 * b + 2 * u -
      2 * v) / 2) * hg1
  have hWnn : 0 ≤ W := by rw [hW]; positivity
  have h1t : 0 ≤ 1 - t := by linarith
  have k1 : 0 ≤ (1 - t) * W := mul_nonneg h1t hWnn
  have k2 : 0 ≤ (2 - t) * r := mul_nonneg (by linarith) hr
  have k3 : 0 ≤ 2 * (1 - t) * ((u - v) / 2 - (m + 4 - 1 - t) * ((a - b) / 2)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-! ### `λ₂(bull) ≥ τ_n` -/

section BullLower

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u a b v : Fin n}

/-- The quadratic form of a generalized bull dominates the edges of `u - a - b - v` and the
edges from the other vertices to `a` and `b`. -/
lemma bull_quad_ge (hB : IsGenBull G u a b v) (x : Fin n → ℝ) :
    (x u - x a) ^ 2 + (x a - x b) ^ 2 + (x b - x v) ^ 2 +
      ∑ w ∈ rest u a b v, ((x w - x a) ^ 2 + (x w - x b) ^ 2) ≤
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  obtain ⟨-, hua, hab, hbv, nub, nuv, nav, hw⟩ := id hB
  set R := rest u a b v with hR
  set f : Fin n → Fin n → ℝ := fun i j => if G.Adj i j then (x i - x j) ^ 2 else 0
    with hfdef
  have hf : ∀ i j, 0 ≤ f i j := fun i j => by simp only [hfdef]; split_ifs <;> positivity
  have hfR : ∀ i, 0 ≤ ∑ w ∈ R, f i w := fun i => Finset.sum_nonneg (fun w _ => hf i w)
  have gu : (x u - x a) ^ 2 ≤ ∑ j, f u j := by
    rw [sum_split hB (f u)]
    have : f u a = (x u - x a) ^ 2 := by simp [hfdef, hua]
    linarith [hf u u, hf u b, hf u v, hfR u]
  have gv : (x v - x b) ^ 2 ≤ ∑ j, f v j := by
    rw [sum_split hB (f v)]
    have : f v b = (x v - x b) ^ 2 := by simp [hfdef, hbv.symm]
    linarith [hf v u, hf v a, hf v v, hfR v]
  have hRa : ∑ w ∈ R, f a w = ∑ w ∈ R, (x w - x a) ^ 2 := by
    apply Finset.sum_congr rfl
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    simp only [hfdef, if_pos (hw w h1 h2 h3 h4).1.symm]
    ring
  have hRb : ∑ w ∈ R, f b w = ∑ w ∈ R, (x w - x b) ^ 2 := by
    apply Finset.sum_congr rfl
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    simp only [hfdef, if_pos (hw w h1 h2 h3 h4).2.1.symm]
    ring
  have ga : (x a - x u) ^ 2 + (x a - x b) ^ 2 + ∑ w ∈ R, (x w - x a) ^ 2 ≤ ∑ j, f a j := by
    rw [sum_split hB (f a), hRa]
    have e1 : f a u = (x a - x u) ^ 2 := by simp [hfdef, hua.symm]
    have e2 : f a b = (x a - x b) ^ 2 := by simp [hfdef, hab]
    linarith [hf a a, hf a v]
  have gb : (x b - x a) ^ 2 + (x b - x v) ^ 2 + ∑ w ∈ R, (x w - x b) ^ 2 ≤ ∑ j, f b j := by
    rw [sum_split hB (f b), hRb]
    have e1 : f b a = (x b - x a) ^ 2 := by simp [hfdef, hab.symm]
    have e2 : f b v = (x b - x v) ^ 2 := by simp [hfdef, hbv]
    linarith [hf b b, hf b u]
  have gw : ∑ w ∈ R, ((x w - x a) ^ 2 + (x w - x b) ^ 2) ≤ ∑ w ∈ R, ∑ j, f w j := by
    apply Finset.sum_le_sum
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    obtain ⟨wa, wb, -, -⟩ := hw w h1 h2 h3 h4
    rw [sum_split hB (f w)]
    have e1 : f w a = (x w - x a) ^ 2 := by simp [hfdef, wa]
    have e2 : f w b = (x w - x b) ^ 2 := by simp [hfdef, wb]
    linarith [hf w u, hf w v, hf w w, hfR w]
  have hsplit : ∑ w ∈ R, ((x w - x a) ^ 2 + (x w - x b) ^ 2) =
      ∑ w ∈ R, (x w - x a) ^ 2 + ∑ w ∈ R, (x w - x b) ^ 2 := Finset.sum_add_distrib
  rw [quad_eq]
  change _ ≤ (∑ i, ∑ j, f i j) / 2
  rw [sum_split hB (fun i => ∑ j, f i j)]
  have e3 : (x a - x u) ^ 2 = (x u - x a) ^ 2 := by ring
  have e4 : (x b - x a) ^ 2 = (x a - x b) ^ 2 := by ring
  have e5 : (x v - x b) ^ 2 = (x b - x v) ^ 2 := by ring
  linarith

/-- For a generalized bull, `xᵀ L x ≥ τ_n ‖x‖²` for every `x ⟂ 1`. -/
theorem bull_lower_arch (hB : IsGenBull G u a b v) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    tau n * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have hq := bull_quad_ge hB x
  have hcard := card_rest hB
  set R := rest u a b v with hR
  set m : ℝ := (R.card : ℝ) with hm
  set s := ∑ w ∈ R, x w with hs
  set q := ∑ w ∈ R, x w ^ 2 with hqdef
  have hS : ∑ w ∈ R, ((x w - x a) ^ 2 + (x w - x b) ^ 2) =
      2 * q - 2 * (x a + x b) * s + m * (x a ^ 2 + x b ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hqdef, hs, hm]
    ring
  have hxx : x ⬝ᵥ x = x u ^ 2 + x a ^ 2 + x b ^ 2 + x v ^ 2 + q := by
    simp only [dotProduct]
    rw [sum_split hB (fun i => x i * x i)]
    simp only [hqdef, pow_two]
    rfl
  have hsum : x u + x a + x b + x v + s = 0 := by
    rw [← hx, sum_split hB x]
  have hcs : s ^ 2 ≤ m * q := by
    have := sq_sum_le_card_mul_sum_sq (s := R) (f := x)
    simpa [hs, hqdef, hm] using this
  have hq0 : 0 ≤ q := Finset.sum_nonneg (fun w _ => sq_nonneg (x w))
  have hm0 : 0 ≤ m := by positivity
  set c := s / m with hc
  have hmc : m * c = s := by
    rcases hm0.lt_or_eq with h | h
    · rw [hc]; field_simp
    · have : s = 0 := by nlinarith [sq_nonneg s]
      rw [this, ← h]; ring
  have hr : 0 ≤ q - m * c ^ 2 := by
    rcases hm0.lt_or_eq with h | h
    · have : m * c ^ 2 = s ^ 2 / m := by rw [hc]; field_simp
      rw [this, sub_nonneg, div_le_iff₀ h]
      linarith
    · rw [← h]; simpa using hq0
  have hn4 : (n : ℝ) = m + 4 := by rw [hm]; exact_mod_cast hcard
  have hroot := tau_root n
  rw [hn4] at hroot
  have hlt := (tau_mem n (by omega)).2.1
  have key := bull_ineq m (tau n) (x u) (x a) (x b) (x v) c (q - m * c ^ 2) hm0 hlt
    (by linarith) (by rw [hmc]; linarith) hr
  have e1 : m * c ^ 2 + (q - m * c ^ 2) = q := by ring
  rw [e1, hmc] at key
  rw [hxx]
  linarith

end BullLower

/-! ### `λ₂(bull) ≤ τ_n` via the explicit eigenvector -/

section BullUpper

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u a b v : Fin n}

/-- The test vector `(e_u - e_v) + s (e_a - e_b)`. -/
def bullVec (u a b v : Fin n) (s : ℝ) : Fin n → ℝ := fun i =>
  if i = u then 1 else if i = v then -1 else if i = a then s else if i = b then -s else 0

omit [DecidableRel G.Adj] in
lemma bullVec_vals (hB : IsGenBull G u a b v) (s : ℝ) :
    bullVec u a b v s u = 1 ∧ bullVec u a b v s v = -1 ∧ bullVec u a b v s a = s ∧
      bullVec u a b v s b = -s ∧ ∀ w ∈ rest u a b v, bullVec u a b v s w = 0 := by
  obtain ⟨hua, hub, huv, hab, hav, hbv⟩ := bull_ne hB
  refine ⟨by simp [bullVec], by simp [bullVec, huv.symm], ?_, ?_, ?_⟩
  · simp [bullVec, hua.symm, hav]
  · simp [bullVec, hub.symm, hbv, hab.symm]
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hw
    simp [bullVec, h1, h2, h3, h4]

lemma bullVec_quad (hB : IsGenBull G u a b v) (s : ℝ) :
    bullVec u a b v s ⬝ᵥ (G.lapMatrix ℝ *ᵥ bullVec u a b v s) =
      (1 - s) ^ 2 + (2 * s) ^ 2 + (1 - s) ^ 2 + (rest u a b v).card * (2 * s ^ 2) := by
  obtain ⟨-, hua, hab, hbv, nub, nuv, nav, hw⟩ := id hB
  obtain ⟨zu, zv, za, zb, zR⟩ := bullVec_vals hB s
  set z := bullVec u a b v s
  set R := rest u a b v with hR
  set f : Fin n → Fin n → ℝ := fun i j => if G.Adj i j then (z i - z j) ^ 2 else 0
    with hfdef
  have hRR : ∀ i ∈ R, ∑ w ∈ R, f i w = 0 := by
    intro i hi
    apply Finset.sum_eq_zero
    intro w hwR
    simp [hfdef, zR i hi, zR w hwR]
  have hRu : ∑ w ∈ R, f u w = 0 := by
    apply Finset.sum_eq_zero
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    have : ¬ G.Adj u w := fun h => (hw w h1 h2 h3 h4).2.2.1 h.symm
    simp [hfdef, this]
  have hRv : ∑ w ∈ R, f v w = 0 := by
    apply Finset.sum_eq_zero
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    have : ¬ G.Adj v w := fun h => (hw w h1 h2 h3 h4).2.2.2 h.symm
    simp [hfdef, this]
  have hRa : ∑ w ∈ R, f a w = R.card * s ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => s ^ 2), Finset.sum_const, nsmul_eq_mul]
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    simp [hfdef, (hw w h1 h2 h3 h4).1.symm, za, zR w hwR]
  have hRb : ∑ w ∈ R, f b w = R.card * s ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => s ^ 2), Finset.sum_const, nsmul_eq_mul]
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    simp [hfdef, (hw w h1 h2 h3 h4).2.1.symm, zb, zR w hwR]
  have hgw : ∀ w ∈ R, ∑ j, f w j = 2 * s ^ 2 := by
    intro w hwR
    obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hwR
    obtain ⟨wa, wb, wu, wv⟩ := hw w h1 h2 h3 h4
    rw [sum_split hB (f w), hRR w hwR]
    simp [hfdef, wa, wb, wu, wv, za, zb, zR w hwR]
    ring
  have hgR : ∑ w ∈ R, ∑ j, f w j = R.card * (2 * s ^ 2) := by
    rw [Finset.sum_congr rfl hgw, Finset.sum_const, nsmul_eq_mul]
  have gu : ∑ j, f u j = (1 - s) ^ 2 := by
    rw [sum_split hB (f u), hRu]
    simp [hfdef, hua, nub, nuv, zu, za]
  have gv : ∑ j, f v j = (1 - s) ^ 2 := by
    rw [sum_split hB (f v), hRv]
    have h1 : ¬ G.Adj v u := fun h => nuv h.symm
    have h2 : ¬ G.Adj v a := fun h => nav h.symm
    simp [hfdef, h1, h2, hbv.symm, zv, zb]
    ring
  have ga : ∑ j, f a j = (1 - s) ^ 2 + (2 * s) ^ 2 + R.card * s ^ 2 := by
    rw [sum_split hB (f a), hRa]
    simp [hfdef, hua.symm, hab, nav, zu, za, zb]
    ring
  have gb : ∑ j, f b j = (1 - s) ^ 2 + (2 * s) ^ 2 + R.card * s ^ 2 := by
    rw [sum_split hB (f b), hRb]
    have h1 : ¬ G.Adj b u := fun h => nub h.symm
    simp [hfdef, h1, hab.symm, hbv, zv, za, zb]
    ring
  rw [quad_eq]
  change (∑ i, ∑ j, f i j) / 2 = _
  rw [sum_split hB (fun i => ∑ j, f i j)]
  rw [gu, gv, ga, gb, hgR]
  ring

omit [DecidableRel G.Adj] in
lemma bullVec_sum (hB : IsGenBull G u a b v) (s : ℝ) : ∑ i, bullVec u a b v s i = 0 := by
  obtain ⟨zu, zv, za, zb, zR⟩ := bullVec_vals hB s
  rw [sum_split hB, zu, zv, za, zb, Finset.sum_eq_zero zR]
  ring

omit [DecidableRel G.Adj] in
lemma bullVec_dot (hB : IsGenBull G u a b v) (s : ℝ) :
    bullVec u a b v s ⬝ᵥ bullVec u a b v s = 2 + 2 * s ^ 2 := by
  obtain ⟨zu, zv, za, zb, zR⟩ := bullVec_vals hB s
  simp only [dotProduct]
  rw [sum_split hB (fun i => bullVec u a b v s i * bullVec u a b v s i)]
  simp only [zu, zv, za, zb]
  rw [Finset.sum_eq_zero (fun w hw => by simp [zR w hw])]
  ring

omit [DecidableRel G.Adj] in
theorem algConn_bull (hB : IsGenBull G u a b v) : algConn G = tau n := by
  classical
  have hcard := card_rest hB
  apply le_antisymm
  · set s : ℝ := 1 - tau n
    have hz0 : bullVec u a b v s ≠ 0 := by
      intro h
      have := (bullVec_vals hB s).1
      rw [h] at this
      simp at this
    have hle := algConn_le G _ hz0 (bullVec_sum hB s)
    rw [bullVec_quad hB s, bullVec_dot hB s] at hle
    have hroot := tau_root n
    have hn4 : (n : ℝ) = ((rest u a b v).card : ℝ) + 4 := by exact_mod_cast hcard
    rw [hn4] at hroot
    have hpos : (0 : ℝ) < 2 + 2 * s ^ 2 := by positivity
    have heq : (1 - s) ^ 2 + (2 * s) ^ 2 + (1 - s) ^ 2 +
        ((rest u a b v).card : ℝ) * (2 * s ^ 2) = tau n * (2 + 2 * s ^ 2) := by
      simp only [s]
      linear_combination (2 - 2 * tau n) * hroot
    rw [heq, mul_div_assoc, div_self hpos.ne', mul_one] at hle
    exact hle
  · exact le_algConn (by omega) G _ (fun x _ hx => bull_lower_arch hB x hx)

omit [DecidableRel G.Adj] in
theorem beta_bull (hB : IsGenBull G u a b v) : beta G = tau n := by
  classical
  unfold beta
  rw [algConn_bull hB, algConn_bull (bull_compl hB), max_self]

end BullUpper

/-! ### Attainment, the path `P₄`, and two elementary inequalities -/

/-- The standard generalized bull on `Fin n`: path `0 - 1 - 2 - 3`, every other vertex
joined to `1` and `2`. -/
def stdBull (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j =>
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 3) ∨
      (4 ≤ i.val ∧ (j.val = 1 ∨ j.val = 2))

lemma stdBull_isGenBull (n : ℕ) (hn : 4 ≤ n) :
    IsGenBull (stdBull n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Fin.ext_iff, List.nodup_nil]
    decide
  all_goals try (simp only [stdBull, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]; decide)
  intro w h1 h2 h3 h4
  have h1' : w.val ≠ 0 := fun h => h1 (Fin.ext h)
  have h2' : w.val ≠ 1 := fun h => h2 (Fin.ext h)
  have h3' : w.val ≠ 2 := fun h => h3 (Fin.ext h)
  have h4' : w.val ≠ 3 := fun h => h4 (Fin.ext h)
  simp only [stdBull, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, true_and, and_true,
    true_or, or_true]
  omega

/-- For every order `n ≥ 4` the value `τ_n` is attained by `β`. -/
theorem exists_beta_eq_tau (n : ℕ) (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), beta G = tau n := by
  classical
  exact ⟨stdBull n, beta_bull (stdBull_isGenBull n hn)⟩

lemma pathGraph_four_isGenBull : IsGenBull (SimpleGraph.pathGraph 4) 0 1 2 3 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [SimpleGraph.pathGraph_adj]; decide)

/-- The algebraic connectivity of the path on four vertices is `2 - √2`. -/
theorem algConn_pathGraph_four : algConn (SimpleGraph.pathGraph 4) = 2 - Real.sqrt 2 := by
  rw [algConn_bull pathGraph_four_isGenBull, tau_four]

/-- The completing-the-square step of the deletion criterion (Lemma 5.3). -/
theorem deletion_ineq (k d p q r : ℝ) (hk : 0 < k) (hd : 0 < d) :
    k / (k + d) * (p - q) ^ 2 ≤ k / d * (p - r) ^ 2 + (r - q) ^ 2 := by
  have hkd : 0 < k + d := by linarith
  have key : k / d * (p - r) ^ 2 + (r - q) ^ 2 - k / (k + d) * (p - q) ^ 2 =
      (k * (p - r) - d * (r - q)) ^ 2 / (d * (k + d)) := by
    field_simp
    ring
  have : 0 ≤ (k * (p - r) - d * (r - q)) ^ 2 / (d * (k + d)) := by positivity
  linarith

/-- `t (N - t)` is strictly increasing on `(-∞, N/2]`; used for `t ∈ [0, N/2]`. -/
theorem mul_sub_lt_mul_sub (N s t : ℝ) (hst : s < t) (ht : t ≤ N / 2) :
    s * (N - s) < t * (N - t) := by
  have h : t * (N - t) - s * (N - s) = (t - s) * (N - t - s) := by ring
  have h1 : 0 < t - s := by linarith
  have h2 : 0 < N - t - s := by linarith
  nlinarith [mul_pos h1 h2]

/-! ### The dominating-edge bound behind `λ₃ ≥ 1` (proof of Lemma 3.1) -/

section Dominating

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a b : Fin n}

omit [DecidableRel G.Adj] in
lemma sum_split2 (hab : a ≠ b) (g : Fin n → ℝ) :
    ∑ i, g i = g a + g b + ∑ i ∈ Finset.univ.filter (fun i => i ≠ a ∧ i ≠ b), g i := by
  have hu : (Finset.univ : Finset (Fin n)) =
      insert a (insert b (Finset.univ.filter (fun i => i ≠ a ∧ i ≠ b))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  conv_lhs => rw [hu]
  rw [Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp
  · simp [hab]

/-- If `ab` is a dominating edge of `G`, then `xᵀ L_G x ≥ ‖x‖²` for every `x` vanishing at
`a` and `b`. -/
theorem dominating_quad (h : IsDominatingEdge G a b) (x : Fin n → ℝ) (ha : x a = 0)
    (hb : x b = 0) : x ⬝ᵥ x ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  obtain ⟨hadj, hdom⟩ := h
  have hab : a ≠ b := G.ne_of_adj hadj
  set T := Finset.univ.filter (fun i => i ≠ a ∧ i ≠ b) with hT
  set f : Fin n → Fin n → ℝ := fun i j => if G.Adj i j then (x i - x j) ^ 2 else 0
    with hfdef
  have hf : ∀ i j, 0 ≤ f i j := fun i j => by simp only [hfdef]; split_ifs <;> positivity
  have hrow : ∀ i, f i a + f i b ≤ ∑ j, f i j := by
    intro i
    rw [sum_split2 hab (f i)]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ T) => hf i j)]
  have hcell : ∀ i ∈ T, x i ^ 2 ≤ f i a + f i b := by
    intro i hi
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
    rcases hdom i h1 h2 with h' | h'
    · have e : f i a = x i ^ 2 := by simp [hfdef, h', ha]
      linarith [hf i b]
    · have e : f i b = x i ^ 2 := by simp [hfdef, h', hb]
      linarith [hf i a]
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [hfdef, G.adj_comm i j]
    split_ifs <;> ring
  have hab_rows : ∑ i ∈ T, (f i a + f i b) ≤ ∑ j, f a j + ∑ j, f b j := by
    rw [sum_split2 hab (f a), sum_split2 hab (f b)]
    have : ∑ i ∈ T, (f i a + f i b) = ∑ i ∈ T, f a i + ∑ i ∈ T, f b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [hsym i a, hsym i b])
    linarith [hf a a, hf a b, hf b a, hf b b]
  have hxx : x ⬝ᵥ x = ∑ i ∈ T, x i ^ 2 := by
    simp only [dotProduct]
    rw [sum_split2 hab (fun i => x i * x i), ha, hb]
    simp only [mul_zero, zero_add, pow_two]
    rfl
  rw [quad_eq, hxx]
  change _ ≤ (∑ i, ∑ j, f i j) / 2
  rw [sum_split2 hab (fun i => ∑ j, f i j)]
  have h1 : ∑ i ∈ T, x i ^ 2 ≤ ∑ i ∈ T, (f i a + f i b) := Finset.sum_le_sum hcell
  have h2 : ∑ i ∈ T, (f i a + f i b) ≤ ∑ i ∈ T, ∑ j, f i j :=
    Finset.sum_le_sum (fun i _ => hrow i)
  linarith

end Dominating

end BuenoPerez2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open BuenoPerez2026 in
theorem solution {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u a b v : Fin n}
    (hB : IsGenBull G u a b v) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    tau n * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  apply BuenoPerez2026.bull_lower_arch <;> assumption
