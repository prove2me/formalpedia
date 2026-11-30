-- Prove2me | solution 1 for ConstGapCircuits.detectability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:29.891376+00:00
-- url     : https://prove2.me/submissions/11e408e5-5d54-4005-b584-12916bf07c41

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks

open scoped InnerProductSpace

namespace ConstGapCircuits.DetAux

attribute [local instance] Classical.propDecidable

section Core
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsPr (T : E →L[ℂ] E) : Prop := (∀ x, T (T x) = T x) ∧ ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ

lemma pr_inner_self {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : ⟪T x, x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
  calc ⟪T x, x⟫_ℂ = ⟪T (T x), x⟫_ℂ := by rw [hT.1]
    _ = _ := hT.2 _ _

lemma pr_re {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : RCLike.re ⟪T x, x⟫_ℂ = ‖T x‖ ^ 2 := by
  rw [pr_inner_self hT, inner_self_eq_norm_sq]

lemma pr_re' {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : RCLike.re ⟪x, T x⟫_ℂ = ‖T x‖ ^ 2 := by
  rw [← hT.2, pr_re hT]

lemma pyth {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : ‖x - T x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), pr_re' hT]; ring

lemma pr_le {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : ‖T x‖ ≤ ‖x‖ := by
  have h := pyth hT x
  have h2 : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x - T x‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

lemma q_le {T : E →L[ℂ] E} (hT : IsPr T) (x : E) : ‖x - T x‖ ≤ ‖x‖ := by
  have h := pyth hT x
  have h2 : ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖T x‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

lemma q_inner {T : E →L[ℂ] E} (hT : IsPr T) (v w : E) :
    ⟪v, w - T w⟫_ℂ = ⟪v - T v, w - T w⟫_ℂ := by
  have : ⟪T v, w - T w⟫_ℂ = 0 := by
    rw [hT.2, map_sub, hT.1, sub_self, inner_zero_right]
  rw [inner_sub_left, this, sub_zero]

lemma prod_succ {n : ℕ} (p : Fin (n + 1) → E →L[ℂ] E) (x : E) :
    ((List.finRange (n + 1)).map p).prod x = p 0 (((List.finRange n).map (p ∘ Fin.succ)).prod x) := by
  rw [List.finRange_succ, List.map_cons, List.map_map, List.prod_cons, ContinuousLinearMap.mul_apply]

lemma prod_contr : ∀ (n : ℕ) (p : Fin n → E →L[ℂ] E), (∀ j, IsPr (p j)) → ∀ x : E,
    ‖((List.finRange n).map p).prod x‖ ≤ ‖x‖
  | 0, p, _, x => by simp
  | n + 1, p, hp, x => by
    rw [prod_succ]
    exact (pr_le (hp 0) _).trans (prod_contr n (p ∘ Fin.succ) (fun i => hp _) x)

lemma gao_inv : ∀ (n : ℕ) (p : Fin n → E →L[ℂ] E), (∀ j, IsPr (p j)) → ∀ v : E,
    0 ≤ 4 * ∑ j, ‖v - p j v‖ ^ 2 - 3 * ‖v‖ ^ 2
      + 4 * RCLike.re ⟪v, ((List.finRange n).map p).prod v⟫_ℂ
      - ‖((List.finRange n).map p).prod v‖ ^ 2
  | 0, p, _, v => by
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, ContinuousLinearMap.one_apply,
      Finset.univ_eq_empty, Finset.sum_empty, inner_self_eq_norm_sq]
    linarith
  | n + 1, p, hp, v => by
    have ih := gao_inv n (p ∘ Fin.succ) (fun i => hp _) v
    rw [prod_succ, Fin.sum_univ_succ]
    simp only [Function.comp_apply] at ih
    set w := ((List.finRange n).map (p ∘ Fin.succ)).prod v
    have h1 := pyth (hp 0) w
    have h2 : RCLike.re ⟪v, p 0 w⟫_ℂ = RCLike.re ⟪v, w⟫_ℂ - RCLike.re ⟪v - p 0 v, w - p 0 w⟫_ℂ := by
      rw [← q_inner (hp 0), inner_sub_right, map_sub]; ring
    have h3 := re_inner_le_norm (𝕜 := ℂ) (v - p 0 v) (w - p 0 w)
    nlinarith [sq_nonneg (2 * ‖v - p 0 v‖ - ‖w - p 0 w‖)]

lemma gao (n : ℕ) (p : Fin n → E →L[ℂ] E) (hp : ∀ j, IsPr (p j)) (v : E) :
    ‖v‖ ^ 2 - 4 * ∑ j, ‖v - p j v‖ ^ 2 ≤ ‖((List.finRange n).map p).prod v‖ ^ 2 := by
  have h1 := gao_inv n p hp v
  have h2 := norm_sub_sq (𝕜 := ℂ) v (((List.finRange n).map p).prod v)
  nlinarith [sq_nonneg ‖v - ((List.finRange n).map p).prod v‖]

lemma aav_ex : ∀ (n : ℕ) (p : Fin n → E →L[ℂ] E), (∀ j, IsPr (p j)) → ∀ ψ : E,
    ∃ a : Fin n → ℝ, (∀ t, 0 ≤ a t) ∧
      ∑ t, a t ^ 2 = ‖ψ‖ ^ 2 - ‖((List.finRange n).map p).prod ψ‖ ^ 2 ∧
      ∀ i, ‖((List.finRange n).map p).prod ψ - p i (((List.finRange n).map p).prod ψ)‖ ≤
        ∑ t, if (t ≠ i ∧ ¬ (p i * p t = p t * p i)) then a t else 0
  | 0, p, _, ψ => ⟨Fin.elim0, fun t => t.elim0, by simp, fun i => i.elim0⟩
  | n + 1, p, hp, ψ => by
    obtain ⟨a, ha0, hsum, hb⟩ := aav_ex n (p ∘ Fin.succ) (fun i => hp _) ψ
    simp only [Function.comp_apply] at hb
    set w := ((List.finRange n).map (p ∘ Fin.succ)).prod ψ with hw
    have hnn : ∀ (i : Fin n), 0 ≤ ∑ t : Fin n,
        (if (t.succ ≠ i.succ ∧ ¬ (p i.succ * p t.succ = p t.succ * p i.succ)) then a t else 0) := by
      intro i; apply Finset.sum_nonneg; intro t _; split_ifs
      · exact ha0 t
      · exact le_refl 0
    refine ⟨Fin.cons ‖w - p 0 w‖ a, ?_, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simp only [Fin.cons_zero]; exact norm_nonneg _
      · simp only [Fin.cons_succ]; exact ha0 t
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum, prod_succ, ← hw]
      have := pyth (hp 0) w
      linarith
    · intro i
      rw [prod_succ, ← hw, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · have : p 0 w - p 0 (p 0 w) = 0 := by rw [(hp 0).1, sub_self]
        rw [this, norm_zero]
        apply add_nonneg
        · split_ifs
          · exact norm_nonneg _
          · exact le_refl 0
        · apply Finset.sum_nonneg; intro t _; split_ifs
          · exact ha0 _
          · exact le_refl 0
      · have hsucc : ∀ t : Fin n, (t.succ ≠ i.succ ∧ ¬ (p i.succ * p t.succ = p t.succ * p i.succ)) ↔
            (t ≠ i ∧ ¬ (p i.succ * p t.succ = p t.succ * p i.succ)) := by
          intro t; simp only [ne_eq, Fin.succ_inj]
        have hb' : ‖w - p i.succ w‖ ≤ ∑ t : Fin n,
            (if (t.succ ≠ i.succ ∧ ¬ (p i.succ * p t.succ = p t.succ * p i.succ)) then a t else 0) := by
          refine (hb i).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro t _
          exact (if_congr (hsucc t).symm rfl rfl)
        have h0 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        by_cases hc : p i.succ * p 0 = p 0 * p i.succ
        · rw [if_neg (fun h => h.2 hc), zero_add]
          have : p 0 w - p i.succ (p 0 w) = p 0 (w - p i.succ w) := by
            have hcx : p i.succ (p 0 w) = p 0 (p i.succ w) := by
              show (p i.succ * p 0) w = (p 0 * p i.succ) w
              rw [hc]
            rw [map_sub, hcx]
          rw [this]
          exact (pr_le (hp 0) _).trans hb'
        · rw [if_pos ⟨h0, hc⟩]
          have : p 0 w - p i.succ (p 0 w) =
              (w - p i.succ w) - ((w - p 0 w) - p i.succ (w - p 0 w)) := by
            rw [map_sub]; abel
          rw [this]
          calc _ ≤ ‖w - p i.succ w‖ + ‖(w - p 0 w) - p i.succ (w - p 0 w)‖ := norm_sub_le _ _
            _ ≤ ‖w - p i.succ w‖ + ‖w - p 0 w‖ := by
                have := q_le (hp i.succ) (w - p 0 w); linarith
            _ ≤ _ := by linarith

lemma aav {n : ℕ} (ℓ : ℕ) (p : Fin n → E →L[ℂ] E) (hp : ∀ j, IsPr (p j))
    (hcomm : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ (p i * p j = p j * p i))).card ≤ ℓ)
    (ψ : E) :
    ∑ i, ‖((List.finRange n).map p).prod ψ - p i (((List.finRange n).map p).prod ψ)‖ ^ 2 ≤
      (ℓ : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖((List.finRange n).map p).prod ψ‖ ^ 2) := by
  obtain ⟨a, ha0, hsum, hb⟩ := aav_ex n p hp ψ
  set φ := ((List.finRange n).map p).prod ψ
  set S : Fin n → Finset (Fin n) :=
    fun i => Finset.univ.filter (fun j => j ≠ i ∧ ¬ (p i * p j = p j * p i)) with hS
  have h1 : ∀ i, ‖φ - p i φ‖ ^ 2 ≤ ℓ * ∑ t ∈ S i, a t ^ 2 := by
    intro i
    have hb' : ‖φ - p i φ‖ ≤ ∑ t ∈ S i, a t := by
      rw [hS]; dsimp only; rw [Finset.sum_filter]; exact hb i
    have hcs := sq_sum_le_card_mul_sum_sq (s := S i) (f := a)
    have hSc : ((S i).card : ℝ) ≤ ℓ := by exact_mod_cast hcomm i
    have hnn : 0 ≤ ∑ t ∈ S i, a t ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
    calc ‖φ - p i φ‖ ^ 2 ≤ (∑ t ∈ S i, a t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb' 2
      _ ≤ (S i).card * ∑ t ∈ S i, a t ^ 2 := hcs
      _ ≤ ℓ * ∑ t ∈ S i, a t ^ 2 := mul_le_mul_of_nonneg_right hSc hnn
  have h2 : ∑ i, ∑ t ∈ S i, a t ^ 2 = ∑ t, ((S t).card : ℝ) * a t ^ 2 := by
    rw [hS]; dsimp only
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_congr (fun i _ => (show (t ≠ i ∧ ¬ (p i * p t = p t * p i)) ↔
      (i ≠ t ∧ ¬ (p t * p i = p i * p t)) from
        ⟨fun h => ⟨Ne.symm h.1, fun e => h.2 e.symm⟩, fun h => ⟨Ne.symm h.1, fun e => h.2 e.symm⟩⟩))]
  have h3 : ∑ t, ((S t).card : ℝ) * a t ^ 2 ≤ ℓ * ∑ t, a t ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro t _
    have hSc : ((S t).card : ℝ) ≤ ℓ := by exact_mod_cast hcomm t
    exact mul_le_mul_of_nonneg_right hSc (sq_nonneg _)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  calc ∑ i, ‖φ - p i φ‖ ^ 2 ≤ ∑ i, (ℓ : ℝ) * ∑ t ∈ S i, a t ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
    _ = ℓ * ∑ i, ∑ t ∈ S i, a t ^ 2 := by rw [Finset.mul_sum]
    _ = ℓ * ∑ t, ((S t).card : ℝ) * a t ^ 2 := by rw [h2]
    _ ≤ ℓ * (ℓ * ∑ t, a t ^ 2) := mul_le_mul_of_nonneg_left h3 hℓ0
    _ = _ := by rw [hsum]; ring

theorem core (L ℓ : ℕ) (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) (p : Fin L → E →L[ℂ] E) (hp : ∀ j, IsPr (p j))
    (hcomm : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ (p i * p j = p j * p i))).card ≤ ℓ) :
    (1 - ‖(L : ℂ)⁻¹ • ∑ j, p j‖) ≥ 1 / (4 * (L : ℝ)) * (1 - ‖((List.finRange L).map p).prod‖) ∧
    (1 - ‖((List.finRange L).map p).prod‖) ≥
      1 / 4 * min 1 ((L : ℝ) / (ℓ : ℝ) ^ 2 * (1 - ‖(L : ℂ)⁻¹ • ∑ j, p j‖)) := by
  set A := (L : ℂ)⁻¹ • ∑ j, p j with hA
  set K := ((List.finRange L).map p).prod with hK
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hc : ((L : ℂ))⁻¹ = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hAx : ∀ x, RCLike.re ⟪A x, x⟫_ℂ = (L : ℝ)⁻¹ * ∑ j, ‖p j x‖ ^ 2 := by
    intro x
    rw [hA, ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.sum_apply, sum_inner]
    have hj : ∀ j, ⟪p j x, x⟫_ℂ = ((‖p j x‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [pr_inner_self (hp j), inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [hj]
    rw [← Complex.ofReal_sum]
    have hcc : (starRingEnd ℂ) ((L : ℂ)⁻¹) = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcc, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hqsum : ∀ x, ∑ j, ‖x - p j x‖ ^ 2 = L * ‖x‖ ^ 2 - ∑ j, ‖p j x‖ ^ 2 := by
    intro x
    simp only [pyth (hp _), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hKc : ∀ x, ‖K x‖ ≤ ‖x‖ := prod_contr L p hp
  have hK1 : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using hKc x)
  have hK0 : 0 ≤ ‖K‖ := norm_nonneg _
  have hsym : (A : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, hA, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      (hp _).2]
    congr 1
    simp
  constructor
  · set c := (‖K‖ - 1 + 4 * L) / (4 * L) with hcdef
    have hc0 : 0 ≤ c := by rw [hcdef]; apply div_nonneg <;> linarith
    have hbound : ∀ x, RCLike.re ⟪A x, x⟫_ℂ ≤ c * ‖x‖ ^ 2 := by
      intro x
      have g := gao L p hp x
      rw [hqsum] at g
      have hKx : ‖K x‖ ^ 2 ≤ ‖K‖ * ‖x‖ ^ 2 := by
        have h1 := hKc x
        have h2 := K.le_opNorm x
        nlinarith [norm_nonneg (K x), norm_nonneg x]
      rw [hAx, hcdef]
      set s := ∑ j, ‖p j x‖ ^ 2
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have : (L : ℝ)⁻¹ * s * (4 * L) = 4 * s := by
        field_simp
      nlinarith
    have hnonneg : ∀ x, 0 ≤ RCLike.re ⟪A x, x⟫_ℂ := by
      intro x; rw [hAx]; apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hAn : ‖A‖ ≤ c := by
      rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient A hsym]
      apply ciSup_le; intro x
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      by_cases hx : x = 0
      · subst hx; simp; exact hc0
      · have hxp : 0 < ‖x‖ ^ 2 := by positivity
        rw [abs_of_nonneg (div_nonneg (hnonneg x) hxp.le), div_le_iff₀ hxp]
        exact hbound x
    have : 1 - c = 1 / (4 * L) * (1 - ‖K‖) := by
      rw [hcdef]; field_simp; ring
    linarith
  · by_cases hδ : 1 - ‖A‖ ≤ 0
    · have hm : min 1 ((L : ℝ) / (ℓ : ℝ) ^ 2 * (1 - ‖A‖)) ≤ 0 :=
        (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ)
      nlinarith
    · rw [not_le] at hδ
      set m := min 1 ((L : ℝ) / (ℓ : ℝ) ^ 2 * (1 - ‖A‖)) with hm
      have hm1 : m ≤ 1 := min_le_left _ _
      have hm2 : m ≤ (L : ℝ) / (ℓ : ℝ) ^ 2 * (1 - ‖A‖) := min_le_right _ _
      have hm0 : 0 < m := lt_min one_pos (by positivity)
      have hℓ2 : 0 < (ℓ : ℝ) ^ 2 := by positivity
      have hmℓ : m * (ℓ : ℝ) ^ 2 ≤ L * (1 - ‖A‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓ2] at hm2; linarith
      have hKb : ‖K‖ ≤ 1 - m / 4 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
        intro ψ
        have hav := aav ℓ p hp hcomm ψ
        rw [← hK] at hav
        set φ := K ψ
        rw [hqsum φ] at hav
        have hAφ : RCLike.re ⟪A φ, φ⟫_ℂ ≤ ‖A‖ * ‖φ‖ ^ 2 := by
          have h1 := re_inner_le_norm (𝕜 := ℂ) (A φ) φ
          have h2 := A.le_opNorm φ
          nlinarith [norm_nonneg φ]
        rw [hAx] at hAφ
        have hs : ∑ j, ‖p j φ‖ ^ 2 ≤ L * (‖A‖ * ‖φ‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hAφ (show (0 : ℝ) ≤ L by linarith)
          rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
        have hφ2 : (1 + m) * ‖φ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
          have h4 : m * (ℓ : ℝ) ^ 2 * ‖φ‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖φ‖ ^ 2) := by
            nlinarith [sq_nonneg ‖φ‖]
          have h5 : m * ‖φ‖ ^ 2 ≤ ‖ψ‖ ^ 2 - ‖φ‖ ^ 2 := by
            have : (ℓ : ℝ) ^ 2 * (m * ‖φ‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖φ‖ ^ 2) := by linarith
            exact le_of_mul_le_mul_left this hℓ2
          linarith
        have hpoly : 1 ≤ (1 - m / 4) ^ 2 * (1 + m) := by
          have e1 : 0 ≤ m * (1 - m) * (7 - m) :=
            mul_nonneg (mul_nonneg hm0.le (by linarith)) (by linarith)
          nlinarith [sq_nonneg m]
        have hsq : ‖φ‖ ^ 2 ≤ ((1 - m / 4) * ‖ψ‖) ^ 2 := by
          nlinarith [sq_nonneg ‖φ‖, sq_nonneg (1 - m / 4)]
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (norm_nonneg _)) hsq
      linarith

end Core

section Grp
open MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma rep_cont {K : Type} [Group K] [TopologicalSpace K] (ρ : UnitaryRep K) :
    Continuous fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
  continuous_subtype_val.comp ρ.continuous_hom

lemma rep_mul {K : Type} [Group K] [TopologicalSpace K] (ρ : UnitaryRep K) (g h : K) :
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom h = ρ.hom (g * h) := by
  rw [map_mul]; rfl

lemma rep_star {K : Type} [Group K] [TopologicalSpace K] (ρ : UnitaryRep K) (g : K) :
    star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = ρ.hom g⁻¹ := by
  rw [map_inv]; rfl

lemma mul_int {α : Type} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (f : α → Matrix (Fin d) (Fin d) ℂ) (hf : Integrable f μ) (X : Matrix (Fin d) (Fin d) ℂ) :
    X * ∫ a, f a ∂μ = ∫ a, X * f a ∂μ := by
  have := (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) X).integral_comp_comm hf
  simp only [ContinuousLinearMap.mul_apply'] at this
  exact this.symm

lemma int_mul {α : Type} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (f : α → Matrix (Fin d) (Fin d) ℂ) (hf : Integrable f μ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (∫ a, f a ∂μ) * X = ∫ a, f a * X ∂μ := by
  have := ((ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)).flip X).integral_comp_comm hf
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at this
  exact this.symm

section K
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
variable (ρ : UnitaryRep K)
set_option linter.unusedSectionVars false

instance haar_leftInv : (haarProbability (G := K)).IsMulLeftInvariant := by
  unfold haarProbability; infer_instance

lemma rep_int (μ : Measure K) [IsFiniteMeasure μ] :
    Integrable (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) μ :=
  (rep_cont ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mul_P (h : K) : (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
    invariantProjector ρ = invariantProjector ρ := by
  unfold invariantProjector moment
  rw [mul_int _ (rep_int ρ _)]
  simp_rw [rep_mul]
  exact integral_mul_left_eq_self (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) h

lemma P_mul_P : invariantProjector ρ * invariantProjector ρ = invariantProjector ρ := by
  nth_rewrite 1 [invariantProjector, moment]
  rw [int_mul _ (rep_int ρ _)]
  simp_rw [mul_P]
  simp

lemma starP_mul (h : K) : star (invariantProjector ρ) *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = star (invariantProjector ρ) := by
  have := congrArg star (mul_P ρ h⁻¹)
  rwa [star_mul, rep_star, inv_inv] at this

lemma mul_P_eq (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) : X * invariantProjector ρ =
    ∫ g, X * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(haarProbability (G := K)) := by
  unfold invariantProjector moment
  exact mul_int _ (rep_int ρ _) X

lemma star_P : star (invariantProjector ρ) = invariantProjector ρ := by
  have h1 : star (invariantProjector ρ) * invariantProjector ρ = star (invariantProjector ρ) := by
    rw [mul_P_eq]
    simp_rw [starP_mul]
    simp
  have h2 := congrArg star h1
  rw [star_mul, star_star] at h2
  exact h1.symm.trans h2

lemma P_mul (h : K) : invariantProjector ρ *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = invariantProjector ρ := by
  have := starP_mul ρ h
  rwa [star_P] at this

end K

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

def resRep (H : ClosedSubgroup G) (ρ : UnitaryRep G) : UnitaryRep H where
  dim := ρ.dim
  hom := ρ.hom.comp (SubgroupClass.subtype H)
  continuous_hom := ρ.continuous_hom.comp continuous_subtype_val

lemma sub_int (H : ClosedSubgroup G) (ρ : UnitaryRep G) : subgroupProjector H ρ =
    ∫ h : H, (ρ.hom (h : G) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(haarProbability (G := H)) := by
  unfold subgroupProjector moment haarOn
  rw [integral_map continuous_subtype_val.aemeasurable (rep_cont ρ).aestronglyMeasurable]

lemma sub_eq (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector H ρ = invariantProjector (resRep H ρ) := by
  rw [sub_int]; rfl

lemma subP_idem (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector H ρ * subgroupProjector H ρ = subgroupProjector H ρ := by
  rw [sub_eq]; exact P_mul_P (resRep H ρ)

lemma subP_star (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    star (subgroupProjector H ρ) = subgroupProjector H ρ := by
  rw [sub_eq]; exact star_P (resRep H ρ)

lemma Pi_subP (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    invariantProjector ρ * subgroupProjector H ρ = invariantProjector ρ := by
  unfold subgroupProjector moment
  rw [mul_int _ (rep_int ρ _)]
  simp_rw [P_mul]
  simp

lemma subP_Pi (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector H ρ * invariantProjector ρ = invariantProjector ρ := by
  unfold subgroupProjector moment
  rw [int_mul _ (rep_int ρ _)]
  simp_rw [mul_P]
  simp

lemma rep_int_H (H : ClosedSubgroup G) (ρ : UnitaryRep G) :
    Integrable (fun h : H => (ρ.hom (h : G) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ))
      (haarProbability (G := H)) :=
  rep_int (resRep H ρ) _

lemma comm_P (Hi Hj : ClosedSubgroup G) (ρ : UnitaryRep G)
    (hc : ∀ a : Hi, ∀ b : Hj, (a : G) * b = (b : G) * a) :
    subgroupProjector Hi ρ * subgroupProjector Hj ρ = subgroupProjector Hj ρ * subgroupProjector Hi ρ := by
  have key : ∀ a : Hi, (ρ.hom (a : G) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * subgroupProjector Hj ρ =
      subgroupProjector Hj ρ * ρ.hom (a : G) := by
    intro a
    rw [sub_int Hj, mul_int _ (rep_int_H Hj ρ), int_mul _ (rep_int_H Hj ρ)]
    congr 1; funext b
    rw [rep_mul, rep_mul, hc a b]
  rw [sub_int Hi, int_mul _ (rep_int_H Hi ρ), mul_int _ (rep_int_H Hi ρ)]
  congr 1; funext a
  exact key a

lemma isPr_mat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (h1 : M * M = M) (h2 : star M = M) :
    IsPr (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M) := by
  constructor
  · intro x
    show (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M * Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M) x = _
    rw [← map_mul, h1]
  · intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, h2]

lemma list_pi {ι R : Type} [Ring R] (P : ι → R) (Pz : R) (hPiP : ∀ j, Pz * P j = Pz) :
    ∀ l : List ι, Pz * (l.map P).prod = Pz
  | [] => by simp
  | a :: l => by rw [List.map_cons, List.prod_cons, ← mul_assoc, hPiP, list_pi P Pz hPiP l]

lemma list_sub {ι R : Type} [Ring R] (P : ι → R) (Pz : R) (hPiPi : Pz * Pz = Pz)
    (hPiP : ∀ j, Pz * P j = Pz) (hPPi : ∀ j, P j * Pz = Pz) :
    ∀ l : List ι, l ≠ [] → (l.map P).prod - Pz = (l.map (fun j => P j - Pz)).prod
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := list_sub P Pz hPiPi hPiP hPPi (b :: l) (List.cons_ne_nil _ _)
    rw [List.map_cons (f := fun j => P j - Pz), List.prod_cons, ← ih, List.map_cons, List.prod_cons]
    rw [sub_mul, mul_sub, mul_sub, hPPi, list_pi P Pz hPiP, hPiPi]
    abel

end Grp

end ConstGapCircuits.DetAux

open ConstGapCircuits ConstGapCircuits.DetAux in
attribute [local instance] Classical.propDecidable in
theorem solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (L ℓ : ℕ) (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) (H : Fin L → ClosedSubgroup G)
    (hcomm : ∀ i : Fin L, (Finset.univ.filter (fun j : Fin L =>
      j ≠ i ∧ ¬ (∀ a : H i, ∀ b : H j, (a : G) * b = (b : G) * a))).card ≤ ℓ)
    (ρ : UnitaryRep G) :
    (1 - opNorm ((L : ℂ)⁻¹ • (∑ j, subgroupProjector (H j) ρ) - invariantProjector ρ)) ≥
      (1 / (4 * (L : ℝ))) * (1 - opNorm
        ((((List.finRange L).map (fun j => subgroupProjector (H j) ρ)).prod) - invariantProjector ρ)) ∧
    (1 - opNorm ((((List.finRange L).map (fun j => subgroupProjector (H j) ρ)).prod) - invariantProjector ρ)) ≥
      (1 / 4 : ℝ) * min 1 ((L : ℝ) / (ℓ : ℝ)^2 *
        (1 - opNorm ((L : ℂ)⁻¹ • (∑ j, subgroupProjector (H j) ρ) - invariantProjector ρ))) := by
  have hPiPi := P_mul_P ρ
  have hPis := star_P ρ
  have hM1 : ∀ j, (subgroupProjector (H j) ρ - invariantProjector ρ) *
      (subgroupProjector (H j) ρ - invariantProjector ρ) =
      subgroupProjector (H j) ρ - invariantProjector ρ := by
    intro j
    rw [sub_mul, mul_sub, mul_sub, subP_idem, subP_Pi, Pi_subP, hPiPi]; abel
  have hM2 : ∀ j, star (subgroupProjector (H j) ρ - invariantProjector ρ) =
      subgroupProjector (H j) ρ - invariantProjector ρ := by
    intro j; rw [star_sub, subP_star, hPis]
  set Φ := Matrix.toEuclideanCLM (n := Fin ρ.dim) (𝕜 := ℂ) with hΦ
  set p : Fin L → _ := fun j => Φ (subgroupProjector (H j) ρ - invariantProjector ρ) with hpdef
  have hp : ∀ j, IsPr (p j) := fun j => isPr_mat _ (hM1 j) (hM2 j)
  have hcommp : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ (p i * p j = p j * p i))).card ≤ ℓ := by
    intro i
    refine le_trans (Finset.card_le_card ?_) (hcomm i)
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hji, hnc⟩
    refine ⟨hji, fun hsub => hnc ?_⟩
    have hPc := comm_P (H i) (H j) ρ hsub
    simp only [hpdef]
    rw [← map_mul, ← map_mul]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, subP_Pi, Pi_subP, subP_Pi, Pi_subP, hPiPi, hPc]
  have hne : List.finRange L ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hKeq := list_sub (fun j => subgroupProjector (H j) ρ) (invariantProjector ρ) hPiPi
    (fun j => Pi_subP (H j) ρ) (fun j => subP_Pi (H j) ρ) (List.finRange L) hne
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hAeq : (L : ℂ)⁻¹ • (∑ j, subgroupProjector (H j) ρ) - invariantProjector ρ =
      (L : ℂ)⁻¹ • ∑ j, (subgroupProjector (H j) ρ - invariantProjector ρ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hL0, one_smul]
  have hc := core L ℓ hL hℓ p hp hcommp
  unfold opNorm
  rw [hKeq, hAeq, map_list_prod, List.map_map, map_smul, map_sum]
  exact hc
