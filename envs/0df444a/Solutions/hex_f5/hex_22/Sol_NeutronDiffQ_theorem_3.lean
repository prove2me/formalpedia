-- Prove2me | solution 1 for NeutronDiffQ.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:22:50.152743+00:00
-- url     : https://prove2.me/submissions/511c682a-be76-4c10-be1d-d2c90451403c

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open MeasureTheory
open scoped Matrix
open NeutronDiffQ

namespace T3Aux

/-! ### The 3D mass matrix (as in the accepted proof of Lemma 3) -/

theorem poly_int (a b c0 c1 c2 : ℝ) : ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem tent_cont : Continuous fun s : ℝ => max 0 (1 - |s|) := by fun_prop

/-- `∫ T(s) T(s + c)` for the unit tent `T`, integer shifts `c ∈ {-1, 0, 1}`. -/
theorem tent_int (c : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ∫ s, max 0 (1 - |s|) * max 0 (1 - |s + c|) = if c = 0 then 2 / 3 else 1 / 6 := by
  have hcont : Continuous fun s : ℝ => max 0 (1 - |s|) * max 0 (1 - |s + c|) :=
    tent_cont.mul (tent_cont.comp (by fun_prop))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1) 1) (fun s hs => by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    have : 1 ≤ |s| := by
      rcases hs with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le)
    rw [max_eq_left (by linarith), zero_mul]),
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  rcases hc with rfl | rfl | rfl
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 1 + 2 * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonpos h2]
      rw [max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 1 + (-2) * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonneg h1]
      rw [max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + (-1) * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos h2, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_left (show 1 - (x + 1) ≤ 0 by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_left (show 1 - -(x + -1) ≤ 0 by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 1 * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg h1, abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num

/-- The 1D mass matrix entry `∫₀¹ φ_a φ_b`. -/
noncomputable def e1 (n a b : ℕ) : ℝ :=
  if a = b then 2 / 3 / n else if a + 1 = b ∨ b + 1 = a then 1 / 6 / n else 0

theorem hat_int (n a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ x in Set.Ioo (0 : ℝ) 1, hat n (a + 1) x * hat n (b + 1) x = e1 n a b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    have han : (a : ℝ) + 2 ≤ n := by exact_mod_cast ha
    have : 1 ≤ |(n : ℝ) * x - ((a + 1 : ℕ) : ℝ)| := by
      push_cast
      rcases hx with h | h
      · exact le_abs.2 (Or.inr (by nlinarith))
      · exact le_abs.2 (Or.inl (by nlinarith))
    simp only [hat]; rw [max_eq_left (by linarith), zero_mul])]
  simp only [hat]
  rw [Measure.integral_comp_mul_left (fun t => max 0 (1 - |t - ((a + 1 : ℕ) : ℝ)|) *
    max 0 (1 - |t - ((b + 1 : ℕ) : ℝ)|)) (n : ℝ)]
  rw [← integral_add_right_eq_self _ ((a + 1 : ℕ) : ℝ)]
  simp only [add_sub_cancel_right, abs_inv, abs_of_pos hn, smul_eq_mul]
  have hs : ∀ x : ℝ, x + ((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = x + ((a : ℝ) - b) := fun x => by
    push_cast; ring
  simp only [hs]
  unfold e1
  rcases lt_trichotomy a b with h | rfl | h
  · rcases Nat.lt_or_ge (a + 1) b with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : (a : ℝ) - b ≤ -2 := by
        have : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inr (by linarith [(abs_lt.1 hs).2]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : b = a + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inl rfl), tent_int _ (by right; right; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp
  · rw [if_pos rfl, sub_self, tent_int _ (Or.inl rfl), if_pos rfl]; field_simp
  · rcases Nat.lt_or_ge (b + 1) a with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : 2 ≤ (a : ℝ) - b := by
        have : (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : b + 2 ≤ a)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inl (by linarith [(abs_lt.1 hs).1]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : a = b + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inr rfl), tent_int _ (by right; left; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp

theorem mass_entry (d n : ℕ) (m m' : Node d n) : massMat d n m m' = ∏ i, e1 n (m i) (m' i) := by
  unfold massMat nodal
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hs : openUnitCube d = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ => (∏ i, hat n ((m i : ℕ) + 1) (y i)) * ∏ i, hat n ((m' i : ℕ) + 1) (y i))
    _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i y => hat n ((m i : ℕ) + 1) y * hat n ((m' i : ℕ) + 1) y)]
  exact Finset.prod_congr rfl fun i _ => hat_int n _ _ (by have := (m i).2; omega)
    (by have := (m' i).2; omega)

/-- Gram factor of `e1`: `M¹ = (h/3) I + (h/6) R Rᵀ` with `R` the node-to-cell incidence. -/
theorem e1_gram (n a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    e1 n a b = ∑ k : Fin (n - 1) ⊕ Fin n,
      Sum.elim (fun _ => (1 / 3 / n : ℝ)) (fun _ => (1 / 6 / n : ℝ)) k *
      Sum.elim (fun j : Fin (n - 1) => if (j : ℕ) = a then 1 else 0)
        (fun j : Fin n => if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then 1 else 0) k *
      Sum.elim (fun j : Fin (n - 1) => if (j : ℕ) = b then 1 else 0)
        (fun j : Fin n => if (j : ℕ) = b ∨ (j : ℕ) = b + 1 then (1 : ℝ) else 0) k := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have s1 : ∀ (K c : ℕ) (x : ℝ), c < K →
      ∑ j : Fin K, (if (j : ℕ) = c then x else 0) = x := fun K c x hc => by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = c then x else 0)]; simp [hc]
  have t1 : ∀ j : Fin (n - 1), 1 / 3 / (n : ℝ) * (if (j : ℕ) = a then 1 else 0) *
      (if (j : ℕ) = b then 1 else 0) = if (j : ℕ) = a then (if a = b then (1 / 3 / n : ℝ) else 0)
        else 0 := fun j => by split_ifs <;> first | omega | simp
  have t2 : ∀ j : Fin n, 1 / 6 / (n : ℝ) * (if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then 1 else 0) *
      (if (j : ℕ) = b ∨ (j : ℕ) = b + 1 then 1 else 0) =
        (if (j : ℕ) = a then (if a = b ∨ a = b + 1 then (1 / 6 / n : ℝ) else 0) else 0) +
        (if (j : ℕ) = a + 1 then (if a + 1 = b ∨ a = b then (1 / 6 / n : ℝ) else 0) else 0) :=
    fun j => by split_ifs <;> first | omega | simp
  simp only [t1, t2, Finset.sum_add_distrib, s1 _ _ _ (by omega : a < n - 1),
    s1 _ _ _ (by omega : a < n), s1 _ _ _ (by omega : a + 1 < n)]
  unfold e1
  split_ifs <;> first | omega | ring

theorem e1_nonneg (n a b : ℕ) : 0 ≤ e1 n a b := by unfold e1; split_ifs <;> positivity

theorem e1_symm (n a b : ℕ) : e1 n a b = e1 n b a := by
  unfold e1; split_ifs <;> first | omega | rfl

theorem e1_row (n a : ℕ) : ∑ b : Fin (n - 1), e1 n a b ≤ 1 / n := by
  have hn : (0 : ℝ) ≤ n := by positivity
  have s1 : ∀ (K c : ℕ) (x : ℝ), 0 ≤ x → ∑ j : Fin K, (if (j : ℕ) = c then x else 0) ≤ x :=
    fun K c x hx => by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j = c then x else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> linarith
  have : ∀ b : Fin (n - 1), e1 n a b ≤ (if (b : ℕ) = a then (2 / 3 / n : ℝ) else 0) +
      (if (b : ℕ) = a + 1 then (1 / 6 / n : ℝ) else 0) +
        (if (b : ℕ) + 1 = a then (1 / 6 / n : ℝ) else 0) :=
    fun b => by unfold e1; split_ifs <;> first | omega | simp
  refine (Finset.sum_le_sum fun b _ => this b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h3 : ∑ b : Fin (n - 1), (if (b : ℕ) + 1 = a then 1 / 6 / (n : ℝ) else 0) ≤ 1 / 6 / n := by
    rcases a with _ | a
    · simp; positivity
    · simp only [Nat.add_right_cancel_iff]; exact s1 _ _ _ (by positivity)
  have := s1 (n - 1) a (2 / 3 / n) (by positivity)
  have := s1 (n - 1) (a + 1) (1 / 6 / n) (by positivity)
  have e : 1 / (n : ℝ) = 2 / 3 / n + 1 / 6 / n + 1 / 6 / n := by ring
  linarith

theorem mass_lower (d n : ℕ) (hn : 2 ≤ n) (v : Node d n → ℝ) :
    (1 / 3 / n : ℝ) ^ d * ∑ u, v u ^ 2 ≤ ∑ u, v u * ∑ w, massMat d n u w * v w := by
  set W : Fin (n - 1) ⊕ Fin n → ℝ := Sum.elim (fun _ => (1 / 3 / n : ℝ)) (fun _ => 1 / 6 / n)
  set G : ℕ → Fin (n - 1) ⊕ Fin n → ℝ := fun a => Sum.elim
    (fun j : Fin (n - 1) => if (j : ℕ) = a then 1 else 0)
    (fun j : Fin n => if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then (1 : ℝ) else 0)
  have key : ∀ u w, massMat d n u w = ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n,
      (∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) := fun u w => by
    rw [mass_entry]
    simp only [fun i => e1_gram n (u i) (w i) (by have := (u i).2; omega)
      (by have := (w i).2; omega)]
    rw [Fintype.prod_sum]
    simp only [← Finset.prod_mul_distrib, mul_assoc]
    rfl
  have hκ : ∀ κ : Fin d → Fin (n - 1) ⊕ Fin n,
      (∏ i, W (κ i)) * (∑ u, v u * ∏ i, G (u i) (κ i)) ^ 2 = ∑ u, ∑ w,
        v u * ((∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) * v w) := by
    intro κ
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  have hQ : ∑ u, v u * ∑ w, massMat d n u w * v w =
      ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n, (∏ i, W (κ i)) * (∑ u, v u * ∏ i, G (u i) (κ i)) ^ 2 := by
    simp only [hκ, key, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ u : Node d n, ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n, ∑ w : Node d n,
          v u * ((∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) * v w) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hW : ∀ κ : Fin d → Fin (n - 1) ⊕ Fin n, 0 ≤ ∏ i, W (κ i) := fun κ =>
    Finset.prod_nonneg fun i _ => by rcases κ i with _ | _ <;> simp [W] <;> positivity
  let emb : (Node d n) ↪ (Fin d → Fin (n - 1) ⊕ Fin n) :=
    ⟨fun j => Sum.inl ∘ j, fun _ _ h => funext fun i => Sum.inl_injective (congrFun h i)⟩
  rw [hQ]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (Finset.univ.map emb)) fun κ _ _ => mul_nonneg (hW κ) (sq_nonneg _))
  rw [Finset.sum_map, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hG : ∀ u : Node d n, ∏ i, G (u i) (emb j i) = if j = u then 1 else 0 := fun u => by
    show ∏ i, G (u i) (Sum.inl (j i)) = _
    simp only [G, Sum.elim_inl, Finset.prod_boole]
    simp [funext_iff, Fin.ext_iff]
  have hWj : ∏ i, W (emb j i) = (1 / 3 / n : ℝ) ^ d := by
    show ∏ i, W (Sum.inl (j i)) = _
    simp only [W, Sum.elim_inl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hG, hWj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem mass_upper (d n : ℕ) (v : Node d n → ℝ) :
    ∑ u, v u * ∑ w, massMat d n u w * v w ≤ (1 / n : ℝ) ^ d * ∑ u, v u ^ 2 := by
  have hM : ∀ u w, 0 ≤ massMat d n u w := fun u w => by
    rw [mass_entry]; exact Finset.prod_nonneg fun i _ => e1_nonneg _ _ _
  have hsym : ∀ u w, massMat d n u w = massMat d n w u := fun u w => by
    simp only [mass_entry, e1_symm n (u _)]
  have hR : ∀ u, ∑ w, massMat d n u w ≤ (1 / n : ℝ) ^ d := fun u => by
    simp only [mass_entry]
    rw [← (Fintype.prod_sum fun i (b : Fin (n - 1)) => e1 n (u i) b)]
    refine le_of_le_of_eq (b := ∏ _i : Fin d, (1 / n : ℝ)) ?_ (by simp)
    exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun b _ => e1_nonneg _ _ _)
      fun i _ => e1_row n (u i)
  have hA : ∑ u, ∑ w, massMat d n u w * v w ^ 2 = ∑ u, ∑ w, massMat d n u w * v u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hsym]
  have hB : ∑ u, ∑ w, massMat d n u w * v u ^ 2 ≤ (1 / n : ℝ) ^ d * ∑ u, v u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR u) (sq_nonneg _)
  have hC : ∑ u, v u * ∑ w, massMat d n u w * v w ≤
      ∑ u, ∑ w, (massMat d n u w * v u ^ 2 / 2 + massMat d n u w * v w ^ 2 / 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
      nlinarith [mul_nonneg (hM u w) (sq_nonneg (v u - v w))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hC
  linarith

theorem spec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    lo ≤ eigMin M ∧ eigMin M ≤ hi ∧ lo ≤ eigMax M ∧ eigMax M ≤ hi := by
  have hb : ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    have hw := hherm.mulVec_eigenvectorBasis j
    have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
      have := (hherm.eigenvectorBasis).orthonormal.1 j
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa using this
    have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j := by
      have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
          hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
      simp only [this]
      have : ∑ s, hherm.eigenvectorBasis j s *
          (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
          hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hn, mul_one]
    have := hq (hherm.eigenvectorBasis j)
    rw [hq', hn, mul_one, mul_one] at this
    exact this
  obtain ⟨x0, hx0⟩ : (spectrum ℝ M).Nonempty := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hlo : BddBelow (spectrum ℝ M) := ⟨lo, fun x hx => (hb x hx).1⟩
  have hhi : BddAbove (spectrum ℝ M) := ⟨hi, fun x hx => (hb x hx).2⟩
  exact ⟨le_csInf ⟨x0, hx0⟩ fun x hx => (hb x hx).1, (csInf_le hlo hx0).trans (hb x0 hx0).2,
    (hb x0 hx0).1.trans (le_csSup hhi hx0), csSup_le ⟨x0, hx0⟩ fun x hx => (hb x hx).2⟩


/-! ### Measurability and boundedness of the coefficient data -/

lemma coord_measurable (i : Fin 3) : Measurable (fun x : E3 => x i) :=
  (by fun_prop : Continuous (fun x : E3 => x i)).measurable

lemma measurableSet_box (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ I i} := by
  have : {x : E3 | ∀ i, x i ∈ I i} = ⋂ i, (fun x : E3 => x i) ⁻¹' (I i) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => coord_measurable i (hI i)

lemma measurableSet_Omega : MeasurableSet Omega := by
  have : Omega = {x : E3 | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [Omega, openUnitCube]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma Omega_sub : Omega ⊆ closedCube := by
  intro x hx i
  exact ⟨(hx i).1.le, (hx i).2.le⟩

lemma volume_Omega : volume Omega ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : Omega = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Omega, openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma region_meas (data : NeutronData) (r : Fin data.z) : MeasurableSet (data.region r) := by
  obtain ⟨I, hI, hreg⟩ := data.region_cuboid r
  rw [hreg]
  exact measurableSet_box I fun i => (hI i).1.measurableSet

/-- A function constant on each material region is a.e.-strongly measurable on `Ω`. -/
lemma aesm_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    AEStronglyMeasurable f (volume.restrict Omega) := by
  classical
  let cval : Fin data.z → ℝ := fun r => if h : (data.region r).Nonempty then f h.some else 0
  let g : E3 → ℝ := fun x => ∑ r, (data.region r).indicator (fun _ => cval r) x
  have hg : Measurable g := Finset.measurable_sum _ fun r _ =>
    (measurable_const.indicator (region_meas data r))
  have heq : ∀ x ∈ Omega, g x = f x := by
    intro x hx
    have hxc : x ∈ closedCube := Omega_sub hx
    rw [← data.region_cover] at hxc
    obtain ⟨r0, hr0⟩ := Set.mem_iUnion.mp hxc
    simp only [g]
    rw [Finset.sum_eq_single r0]
    · rw [Set.indicator_of_mem hr0]
      simp only [cval]
      rw [dif_pos ⟨x, hr0⟩]
      exact hf r0 _ (Set.Nonempty.some_mem _) x hr0
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro hxr
      exact Set.disjoint_left.mp (data.region_disjoint hr) hxr hr0
    · simp
  exact (hg.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Omega heq)

lemma Sa_image_finite (data : NeutronData) : (data.Sa '' closedCube).Finite := by
  have : data.Sa '' closedCube ⊆ ⋃ r, data.Sa '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact data.Sa_const r x hx y hy

lemma closedCube_nonempty : closedCube.Nonempty := ⟨0, fun i => by simp⟩

lemma SaMin_pos (data : NeutronData) : 0 < data.SaMin := by
  have hmem := (closedCube_nonempty.image data.Sa).csInf_mem (Sa_image_finite data)
  obtain ⟨x, hx, hxe⟩ := hmem
  unfold NeutronData.SaMin
  rw [← hxe]
  exact data.Sa_pos x hx

lemma SaMin_le (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.SaMin ≤ data.Sa x :=
  csInf_le (Sa_image_finite data).bddBelow ⟨x, hx, rfl⟩

lemma le_SaMax (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.Sa x ≤ data.SaMax :=
  le_csSup (Sa_image_finite data).bddAbove ⟨x, hx, rfl⟩

/-! ### Nodal functions -/

lemma hat_nonneg (n m : ℕ) (r : ℝ) : 0 ≤ hat n m r := le_max_left _ _

lemma hat_le_one (n m : ℕ) (r : ℝ) : hat n m r ≤ 1 := by
  unfold hat
  apply max_le (by norm_num)
  linarith [abs_nonneg ((n : ℝ) * r - m)]

lemma nodal_nonneg (n : ℕ) (m : Node 3 n) (x : E3) : 0 ≤ nodal 3 n m x :=
  Finset.prod_nonneg fun i _ => hat_nonneg _ _ _

lemma nodal_le_one (n : ℕ) (m : Node 3 n) (x : E3) : nodal 3 n m x ≤ 1 :=
  Finset.prod_le_one (fun i _ => hat_nonneg _ _ _) (fun i _ => hat_le_one _ _ _)

lemma nodal_cont (n : ℕ) (m : Node 3 n) : Continuous (nodal 3 n m) := by
  unfold nodal hat; fun_prop

/-! ### Quadratic forms as integrals -/

lemma int_wt (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (u m : Node 3 n) :
    IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * nodal 3 n u x * nodal 3 n m x)
      (volume.restrict Omega) :=
    (hwt.mul (nodal_cont n u).aestronglyMeasurable).mul (nodal_cont n m).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Set.univ
      (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (nodal_nonneg n u x),
        abs_of_nonneg (nodal_nonneg n m x)]
      have h1 := hK x hx
      have hu0 := nodal_nonneg n u x
      have hu1 := nodal_le_one n u x
      have hm0 := nodal_nonneg n m x
      have hm1 := nodal_le_one n m x
      calc |wt x| * nodal 3 n u x * nodal 3 n m x ≤ |wt x| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)) hm1 hm0 (by positivity)
        _ = |wt x| := by ring
        _ ≤ K := h1
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma sq_expand (n : ℕ) (wt : E3 → ℝ) (v : Node 3 n → ℝ) (x : E3) :
    wt x * (∑ u, v u * nodal 3 n u x) ^ 2 =
      ∑ u, ∑ m, v u * v m * (wt x * nodal 3 n u x * nodal 3 n m x) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma quad_eq (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (v : Node 3 n → ℝ) :
    ∑ u, v u * ∑ m, (∫ x in Omega, wt x * nodal 3 n u x * nodal 3 n m x) * v m =
      ∫ x in Omega, wt x * (∑ u, v u * nodal 3 n u x) ^ 2 := by
  have hint := int_wt n wt hwt K hK
  calc ∑ u, v u * ∑ m, (∫ x in Omega, wt x * nodal 3 n u x * nodal 3 n m x) * v m
      = ∑ u, ∑ m, ∫ x in Omega, v u * v m * (wt x * nodal 3 n u x * nodal 3 n m x) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_const_mul]; ring
    _ = ∫ x in Omega, ∑ u, ∑ m, v u * v m * (wt x * nodal 3 n u x * nodal 3 n m x) := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [integral_finsetSum]
          intro m _
          exact (hint u m).const_mul _
        · intro u _
          exact integrable_finsetSum _ fun m _ => (hint u m).const_mul _
    _ = ∫ x in Omega, wt x * (∑ u, v u * nodal 3 n u x) ^ 2 := by
        congr 1; ext x
        rw [sq_expand]

lemma int_wt_sq (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (v : Node 3 n → ℝ) :
    IntegrableOn (fun x => wt x * (∑ u, v u * nodal 3 n u x) ^ 2) Omega := by
  have hint := int_wt n wt hwt K hK
  have e : (fun x => wt x * (∑ u, v u * nodal 3 n u x) ^ 2) =
      fun x => ∑ u, ∑ m, v u * v m * (wt x * nodal 3 n u x * nodal 3 n m x) := by
    ext x; exact sq_expand n wt v x
  rw [e]
  exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun m _ =>
    (hint u m).const_mul _

/-- `Σa,min ⟨v, M v⟩ ≤ ⟨v, A v⟩ ≤ Σa,max ⟨v, M v⟩`. -/
lemma absorb_compare (data : NeutronData) (n : ℕ) (v : Node 3 n → ℝ) :
    data.SaMin * ∑ u, v u * ∑ m, massMat 3 n u m * v m ≤
        ∑ u, v u * ∑ m, absorbMat data n u m * v m ∧
      ∑ u, v u * ∑ m, absorbMat data n u m * v m ≤
        data.SaMax * ∑ u, v u * ∑ m, massMat 3 n u m * v m := by
  set smin := data.SaMin
  set smax := data.SaMax
  have hsmin : 0 < smin := SaMin_pos data
  have hSa_meas := aesm_of_const data data.Sa data.Sa_const
  have hSa_bdd : ∀ x ∈ Omega, |data.Sa x| ≤ smax := by
    intro x hx
    rw [abs_of_pos (data.Sa_pos x (Omega_sub hx))]
    exact le_SaMax data x (Omega_sub hx)
  have hsmax : 0 < smax := by
    have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := by
      intro i; simp; norm_num
    exact (data.Sa_pos _ (Omega_sub hx)).trans_le (le_SaMax data _ (Omega_sub hx))
  have h1 : AEStronglyMeasurable (fun _ : E3 => (1 : ℝ)) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have h1b : ∀ x ∈ Omega, |(fun _ : E3 => (1 : ℝ)) x| ≤ 1 := by intro x _; simp
  have hcmin : AEStronglyMeasurable (fun _ : E3 => smin) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcmax : AEStronglyMeasurable (fun _ : E3 => smax) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcminb : ∀ x ∈ Omega, |(fun _ : E3 => smin) x| ≤ smin := by
    intro x _; simp [abs_of_pos hsmin]
  have hcmaxb : ∀ x ∈ Omega, |(fun _ : E3 => smax) x| ≤ smax := by
    intro x _; simp [abs_of_pos hsmax]
  have hM : ∑ u, v u * ∑ m, massMat 3 n u m * v m =
      ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * (∑ u, v u * nodal 3 n u x) ^ 2 := by
    rw [← quad_eq n _ h1 1 h1b v]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [massMat, one_mul]
    rfl
  have hA : ∑ u, v u * ∑ m, absorbMat data n u m * v m =
      ∫ x in Omega, data.Sa x * (∑ u, v u * nodal 3 n u x) ^ 2 :=
    quad_eq n data.Sa hSa_meas smax hSa_bdd v
  have hconst : ∀ c : ℝ, ∫ x in Omega, (fun _ : E3 => c) x * (∑ u, v u * nodal 3 n u x) ^ 2 =
      c * ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * (∑ u, v u * nodal 3 n u x) ^ 2 := by
    intro c
    rw [← integral_const_mul]
    congr 1; ext x; ring
  constructor
  · rw [hM, hA, ← hconst smin]
    exact setIntegral_mono_on (int_wt_sq n _ hcmin smin hcminb v)
      (int_wt_sq n _ hSa_meas smax hSa_bdd v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (SaMin_le data x (Omega_sub hx)) (sq_nonneg _))
  · rw [hM, hA, ← hconst smax]
    exact setIntegral_mono_on (int_wt_sq n _ hSa_meas smax hSa_bdd v)
      (int_wt_sq n _ hcmax smax hcmaxb v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (le_SaMax data x (Omega_sub hx)) (sq_nonneg _))

lemma SaMax_pos (data : NeutronData) : 0 < data.SaMax := by
  have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := by
    intro i; simp; norm_num
  exact (data.Sa_pos _ (Omega_sub hx)).trans_le (le_SaMax data _ (Omega_sub hx))

/-- The spectral bounds for `A`, `n ≥ 2`. -/
lemma absorb_spec (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) :
    data.SaMin * (1 / 3 / n : ℝ) ^ 3 ≤ eigMin (absorbMat data n) ∧
      eigMin (absorbMat data n) ≤ data.SaMax * (1 / n : ℝ) ^ 3 ∧
    data.SaMin * (1 / 3 / n : ℝ) ^ 3 ≤ eigMax (absorbMat data n) ∧
      eigMax (absorbMat data n) ≤ data.SaMax * (1 / n : ℝ) ^ 3 := by
  have : Nonempty (Node 3 n) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hherm : (absorbMat data n).IsHermitian := by
    ext u w
    simp only [Matrix.conjTranspose_apply, star_trivial, absorbMat]
    congr 1; ext x; ring
  have hsmin := SaMin_pos data
  have hsmax := SaMax_pos data
  refine spec_bounds _ hherm _ _ fun v => ⟨?_, ?_⟩
  · have h1 := mass_lower 3 n hn v
    have h2 := (absorb_compare data n v).1
    calc data.SaMin * (1 / 3 / n : ℝ) ^ 3 * ∑ i, v i ^ 2
        = data.SaMin * ((1 / 3 / n : ℝ) ^ 3 * ∑ i, v i ^ 2) := by ring
      _ ≤ data.SaMin * ∑ u, v u * ∑ m, massMat 3 n u m * v m :=
          mul_le_mul_of_nonneg_left h1 hsmin.le
      _ ≤ _ := h2
  · have h1 := mass_upper 3 n v
    have h2 := (absorb_compare data n v).2
    calc ∑ u, v u * ∑ m, absorbMat data n u m * v m
        ≤ data.SaMax * ∑ u, v u * ∑ m, massMat 3 n u m * v m := h2
      _ ≤ data.SaMax * ((1 / n : ℝ) ^ 3 * ∑ i, v i ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hsmax.le
      _ = _ := by ring

end T3Aux

open T3Aux in
/-- **Theorem 3** (arXiv:2604.05098v2, p. 12). The minimum and maximum eigenvalues of the
absorption matrix `A` are both `Θ(h³)`, and its condition number is `Θ(1)`, as `h = 1/n → 0`, with
constants depending only on the data. -/
theorem solution (data : NeutronData) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMin (absorbMat data n) ∧
        eigMin (absorbMat data n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMax (absorbMat data n) ∧
        eigMax (absorbMat data n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c ≤ condNum (absorbMat data n) ∧ condNum (absorbMat data n) ≤ C) := by
  have hsmin := SaMin_pos data
  have hsmax := SaMax_pos data
  have e : ∀ n : ℕ, (1 / 3 / n : ℝ) ^ 3 = 1 / 27 * (1 / (n : ℝ)) ^ 3 := by
    intro n; rw [div_div, div_pow, div_pow]; ring
  refine ⟨⟨data.SaMin / 27, data.SaMax, by positivity, hsmax, 2, fun n hn => ?_⟩,
    ⟨data.SaMin / 27, data.SaMax, by positivity, hsmax, 2, fun n hn => ?_⟩,
    ⟨data.SaMin / (27 * data.SaMax), 27 * data.SaMax / data.SaMin, by positivity,
      by positivity, 2, fun n hn => ?_⟩⟩
  · obtain ⟨h1, h2, -, -⟩ := absorb_spec data n hn
    rw [e] at h1
    exact ⟨by linarith, h2⟩
  · obtain ⟨-, -, h3, h4⟩ := absorb_spec data n hn
    rw [e] at h3
    exact ⟨by linarith, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := absorb_spec data n hn
    rw [e] at h1 h3
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hh : (0 : ℝ) < (1 / (n : ℝ)) ^ 3 := by positivity
    have hlo : 0 < data.SaMin * (1 / 27 * (1 / (n : ℝ)) ^ 3) := by positivity
    have hmin : 0 < eigMin (absorbMat data n) := hlo.trans_le h1
    unfold condNum
    constructor
    · rw [le_div_iff₀ hmin]
      calc data.SaMin / (27 * data.SaMax) * eigMin (absorbMat data n)
          ≤ data.SaMin / (27 * data.SaMax) * (data.SaMax * (1 / (n : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = data.SaMin * (1 / 27 * (1 / (n : ℝ)) ^ 3) := by field_simp
        _ ≤ eigMax (absorbMat data n) := h3
    · rw [div_le_iff₀ hmin]
      calc eigMax (absorbMat data n) ≤ data.SaMax * (1 / (n : ℝ)) ^ 3 := h4
        _ = 27 * data.SaMax / data.SaMin * (data.SaMin * (1 / 27 * (1 / (n : ℝ)) ^ 3)) := by
            field_simp
        _ ≤ 27 * data.SaMax / data.SaMin * eigMin (absorbMat data n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
