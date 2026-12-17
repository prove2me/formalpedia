-- Prove2me | solution 1 for RandRegSparse.fulfilled_min_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:27.009113+00:00
-- url     : https://prove2.me/submissions/b86dfa4e-628e-4ba1-a9f6-58deb34418a2

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix


namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38

namespace RandRegSparse.MinCutLP

open RandRegSparse Matrix
open scoped Classical

variable {n : ℕ}

abbrev Row (n : ℕ) := (Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ (Fin n ⊕ Fin n))

/-- Constraint matrix of (2.1). -/
noncomputable def A (E : Fin n → Fin n → Prop) : Matrix (Row n) (Fin n × Fin n) ℝ :=
  fun r e => match r with
  | Sum.inl e' => if e' = e then -1 else 0
  | Sum.inr (Sum.inl e') => if e' = e ∧ ¬ E e.1 e.2 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => if e.1 = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr j)) => if e.2 = j then 1 else 0

noncomputable def bvec (D : Fin n → ℝ) : Row n → ℝ :=
  fun r => match r with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr j)) => D j

lemma sum_fst (x : Fin n × Fin n → ℝ) (i : Fin n) :
    ∑ e : Fin n × Fin n, (if e.1 = i then (1 : ℝ) else 0) * x e = ∑ j, x (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq']

lemma sum_snd (x : Fin n × Fin n → ℝ) (j : Fin n) :
    ∑ e : Fin n × Fin n, (if e.2 = j then (1 : ℝ) else 0) * x e = ∑ i, x (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq']

lemma mulVec_le_iff (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) (x : Fin n × Fin n → ℝ) :
    A E *ᵥ x ≤ bvec D ↔ IsFeasibleFlow E D (fun i j => x (i, j)) := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j hE => ?_, fun i => ?_, fun j => ?_⟩
    · have := h (Sum.inl (i, j))
      simp only [mulVec, dotProduct, A, bvec, ite_mul, neg_one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      linarith
    · have h1 := h (Sum.inl (i, j))
      have h2 := h (Sum.inr (Sum.inl (i, j)))
      simp only [mulVec, dotProduct, A, bvec, ite_mul, neg_one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      have : ∑ e : Fin n × Fin n, (if (i, j) = e ∧ ¬E e.1 e.2 then (1 : ℝ) else 0) * x e = x (i, j) := by
        rw [Finset.sum_eq_single (i, j)]
        · simp [hE]
        · intro e _ hne; simp [Ne.symm hne]
        · simp
      simp only [mulVec, dotProduct, A, bvec] at h2
      rw [this] at h2
      linarith
    · have := h (Sum.inr (Sum.inr (Sum.inl i)))
      simp only [mulVec, dotProduct, A, bvec] at this
      rwa [sum_fst] at this
    · have := h (Sum.inr (Sum.inr (Sum.inr j)))
      simp only [mulVec, dotProduct, A, bvec] at this
      rwa [sum_snd] at this
  · intro hx r
    rcases r with e | e | i | j
    · simp only [mulVec, dotProduct, A, bvec, ite_mul, neg_one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linarith [hx.1 e.1 e.2]
    · simp only [mulVec, dotProduct, A, bvec]
      rw [Finset.sum_eq_single e]
      · by_cases hE : E e.1 e.2
        · simp [hE]
        · simp [hE, hx.2.1 e.1 e.2 hE]
      · intro e' _ hne; rw [if_neg (fun h => hne h.1.symm)]; ring
      · simp
    · simp only [mulVec, dotProduct, A, bvec]
      rw [sum_fst]; exact hx.2.2.1 i
    · simp only [mulVec, dotProduct, A, bvec]
      rw [sum_snd]; exact hx.2.2.2 j

lemma transpose_mulVec (E : Fin n → Fin n → Prop) (y : Row n → ℝ) (e : Fin n × Fin n) :
    ((A E)ᵀ *ᵥ y) e = -y (Sum.inl e) + (if ¬ E e.1 e.2 then y (Sum.inr (Sum.inl e)) else 0) +
      y (Sum.inr (Sum.inr (Sum.inl e.1))) + y (Sum.inr (Sum.inr (Sum.inr e.2))) := by
  simp only [mulVec, dotProduct, transpose_apply, A, Fintype.sum_sum_type]
  simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have : ∑ x, (if x = e ∧ ¬E e.1 e.2 then y (Sum.inr (Sum.inl x)) else 0) =
      if E e.1 e.2 then 0 else y (Sum.inr (Sum.inl e)) := by
    rw [Finset.sum_eq_single e]
    · by_cases h : E e.1 e.2 <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; ring

lemma bvec_dot (D : Fin n → ℝ) (y : Row n → ℝ) :
    bvec D ⬝ᵥ y = ∑ i, y (Sum.inr (Sum.inr (Sum.inl i))) + ∑ j, D j * y (Sum.inr (Sum.inr (Sum.inr j))) := by
  simp [dotProduct, bvec, Fintype.sum_sum_type]

/-- LP duality for (2.1): the LP value equals the value of a fractional cover. -/
lemma fulfilled_eq_cover (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) (hD : ∀ j, 0 ≤ D j) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ (∀ i j, E i j → 1 ≤ u i + v j) ∧
      fulfilled E D = ∑ i, u i + ∑ j, D j * v j := by
  have hP : ∃ x, A E *ᵥ x ≤ bvec D := ⟨0, (mulVec_le_iff E D 0).2
    ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩⟩
  have hDual : ∃ y, 0 ≤ y ∧ (A E)ᵀ *ᵥ y = fun _ => (1 : ℝ) := by
    refine ⟨fun r => match r with
      | Sum.inr (Sum.inr (Sum.inl _)) => 1
      | _ => 0, ?_, ?_⟩
    · intro r; rcases r with e | e | i | j <;> simp
    · funext e; rw [transpose_mulVec]; simp
  obtain ⟨x, y, hx, hy, hAy, hval, hopt⟩ := LP.strong_duality_matrix (A E) (bvec D) _ hP hDual
  refine ⟨fun i => y (Sum.inr (Sum.inr (Sum.inl i))), fun j => y (Sum.inr (Sum.inr (Sum.inr j))),
    fun i => hy _, fun j => hy _, fun i j hE => ?_, ?_⟩
  · have := congrFun hAy (i, j)
    rw [transpose_mulVec] at this
    simp only [hE, not_true_eq_false, if_false, add_zero] at this
    have := hy (Sum.inl (i, j))
    simp only [Pi.zero_apply] at this
    linarith
  · rw [← bvec_dot, ← hval]
    have hfx := (mulVec_le_iff E D x).1 hx
    have hsum : (fun _ => (1 : ℝ)) ⬝ᵥ x = ∑ i, ∑ j, x (i, j) := by
      simp [dotProduct, Fintype.sum_prod_type]
    rw [hsum]
    apply le_antisymm
    · apply L38.fulfilled_le hD
      intro x' hx'
      have := hopt (fun e => x' e.1 e.2) ((mulVec_le_iff E D _).2 hx')
      rw [hsum] at this
      simpa [dotProduct, Fintype.sum_prod_type] using this
    · exact L38.le_fulfilled hfx

end RandRegSparse.MinCutLP

namespace RandRegSparse.MinCut

open MeasureTheory Set
open scoped Classical

/-- Threshold rounding of a fractional vertex cover. -/
lemma round_cover {n : ℕ} (E : Fin n → Fin n → Prop) (D u v : Fin n → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hcov : ∀ i j, E i j → 1 ≤ u i + v j) :
    ∃ S : Finset (Fin n), (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j
      ≤ ∑ i, u i + ∑ j, D j * v j := by
  set a : Fin n → ℝ := fun i => min (u i) 1
  set b : Fin n → ℝ := fun j => min (v j) 1
  have ha0 : ∀ i, 0 ≤ a i := fun i => le_min (hu i) zero_le_one
  have ha1 : ∀ i, a i ≤ 1 := fun i => min_le_right _ _
  have hb0 : ∀ j, 0 ≤ b j := fun j => le_min (hv j) zero_le_one
  have hb1 : ∀ j, b j ≤ 1 := fun j => min_le_right _ _
  have hcov' : ∀ i j, E i j → 1 ≤ a i + b j := by
    intro i j h
    simp only [a, b]
    rcases min_choice (u i) 1 with h1 | h1 <;> rcases min_choice (v j) 1 with h2 | h2 <;>
      rw [h1, h2]
    · exact hcov i j h
    · linarith [hu i]
    · linarith [hv j]
    · norm_num
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  set φ : ℝ → ℝ := fun θ => ∑ i, (Iic (a i)).indicator 1 θ +
    ∑ j, D j * (Ioi (1 - b j)).indicator 1 θ
  have hint1 : ∀ i, Integrable ((Iic (a i)).indicator (1 : ℝ → ℝ)) μ :=
    fun i => (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint2 : ∀ j, Integrable ((Ioi (1 - b j)).indicator (1 : ℝ → ℝ)) μ :=
    fun j => (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hφint : Integrable φ μ := by
    apply Integrable.add
    · exact integrable_finset_sum _ (fun i _ => hint1 i)
    · exact integrable_finset_sum _ (fun j _ => (hint2 j).const_mul (D j))
  have hI1 : ∀ i, ∫ θ, (Iic (a i)).indicator (1 : ℝ → ℝ) θ ∂μ = a i := by
    intro i
    rw [integral_indicator_one measurableSet_Iic]
    simp only [μ, Measure.real, Measure.restrict_apply measurableSet_Iic]
    have : Iic (a i) ∩ Ioc 0 1 = Ioc 0 (a i) := by
      ext θ; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans (ha1 i)⟩
    rw [this, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (ha0 i)]
  have hI2 : ∀ j, ∫ θ, (Ioi (1 - b j)).indicator (1 : ℝ → ℝ) θ ∂μ = b j := by
    intro j
    rw [integral_indicator_one measurableSet_Ioi]
    simp only [μ, Measure.real, Measure.restrict_apply measurableSet_Ioi]
    have : Ioi (1 - b j) ∩ Ioc 0 1 = Ioc (1 - b j) 1 := by
      ext θ; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [hb1 j], h2⟩
    rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hb0 j])]
    ring
  have hφ : ∫ θ, φ θ ∂μ = ∑ i, a i + ∑ j, D j * b j := by
    simp only [φ]
    rw [integral_add (integrable_finset_sum _ (fun i _ => hint1 i))
      (integrable_finset_sum _ (fun j _ => (hint2 j).const_mul (D j)))]
    rw [integral_finset_sum _ (fun i _ => hint1 i),
      integral_finset_sum _ (fun j _ => (hint2 j).const_mul (D j))]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => hI1 i)
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul, hI2 j]
  have hN : μ (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    simp only [μ]
    rw [Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  obtain ⟨θ, hθ, hθle⟩ := exists_notMem_null_le_integral hφint hN
  simp only [mem_compl_iff, not_not, mem_Ioc] at hθ
  refine ⟨Finset.univ.filter (fun i => a i < θ), ?_⟩
  -- the cut of `S_θ` is at most `φ θ`
  have hcard : (n : ℝ) - (Finset.univ.filter (fun i => a i < θ)).card =
      ∑ i, (Iic (a i)).indicator (1 : ℝ → ℝ) θ := by
    have h1 : ∑ i, (Iic (a i)).indicator (1 : ℝ → ℝ) θ =
        ((Finset.univ.filter (fun i => θ ≤ a i)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [indicator, mem_Iic, Pi.one_apply]
      split_ifs <;> simp
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => a i < θ)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
    have h3 : ((Finset.univ.filter (fun i => a i < θ)).card : ℝ) +
        ((Finset.univ.filter (fun i => θ ≤ a i)).card : ℝ) = n := by exact_mod_cast h2
    linarith
  have hnb : ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ Finset.univ.filter (fun i => a i < θ), E i j),
      D j ≤ ∑ j, D j * (Ioi (1 - b j)).indicator (1 : ℝ → ℝ) θ := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun j _ => ?_)
    split_ifs with h
    · obtain ⟨i, hi, hE⟩ := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have : θ ∈ Ioi (1 - b j) := by
        simp only [mem_Ioi]; linarith [hcov' i j hE]
      simp [indicator_of_mem this]
    · exact mul_nonneg (hD j) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hab : ∑ i, a i + ∑ j, D j * b j ≤ ∑ i, u i + ∑ j, D j * v j := by
    apply add_le_add
    · exact Finset.sum_le_sum (fun i _ => min_le_left _ _)
    · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hD j))
  have : φ θ ≤ ∑ i, u i + ∑ j, D j * v j := by rw [← hφ] at hab; linarith
  simp only [φ] at this
  linarith

end RandRegSparse.MinCut

namespace RandRegSparse.MinCutMain
open RandRegSparse
open scoped Classical

lemma weak_cut {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) (hD : ∀ j, 0 ≤ D j)
    (S : Finset (Fin n)) :
    fulfilled E D ≤
        (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j := by
  apply L38.fulfilled_le hD
  intro x hx
  set N := Finset.univ.filter (fun j => ∃ i ∈ S, E i j)
  have hsplit := Finset.sum_add_sum_compl S (fun i => ∑ j, x i j)
  have h1 : ∑ i ∈ Sᶜ, ∑ j, x i j ≤ (n : ℝ) - S.card := by
    calc ∑ i ∈ Sᶜ, ∑ j, x i j ≤ ∑ i ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
      _ = (n : ℝ) - S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Fintype.card_fin,
          Nat.cast_sub (by simpa using Finset.card_le_univ S)]
  have h2 : ∑ i ∈ S, ∑ j, x i j ≤ ∑ j ∈ N, D j := by
    calc ∑ i ∈ S, ∑ j, x i j = ∑ i ∈ S, ∑ j ∈ N, x i j := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [← Finset.sum_subset (Finset.subset_univ N)]
          intro j _ hj
          apply hx.2.1
          intro hE
          exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hE⟩)
      _ ≤ ∑ i, ∑ j ∈ N, x i j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro i _ _; exact Finset.sum_nonneg (fun j _ => hx.1 i j)
      _ = ∑ j ∈ N, ∑ i, x i j := Finset.sum_comm
      _ ≤ ∑ j ∈ N, D j := Finset.sum_le_sum (fun j _ => hx.2.2.2 j)
  linarith

end RandRegSparse.MinCutMain

open RandRegSparse in
open scoped Classical in
theorem solution {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ)
    (hD : ∀ j, 0 ≤ D j) :
    (∀ S : Finset (Fin n), fulfilled E D ≤
        (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j) ∧
    ∃ S : Finset (Fin n), fulfilled E D =
        (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j := by
  refine ⟨MinCutMain.weak_cut E D hD, ?_⟩
  obtain ⟨u, v, hu, hv, hcov, heq⟩ := MinCutLP.fulfilled_eq_cover E D hD
  obtain ⟨S, hS⟩ := MinCut.round_cover E D u v hD hu hv hcov
  exact ⟨S, le_antisymm (MinCutMain.weak_cut E D hD S) (heq ▸ hS)⟩
