-- Prove2me | solution 1 for FocusSetRB.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:02:14.749001+00:00
-- url     : https://prove2.me/submissions/9d0d23fc-d298-4095-aebb-18a0bf8291f0

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_b2.hex_8e.Def_FocusSetRB_scaledCount
import Definitions.hex_3b.hex_72.Def_FocusSetRB_IsSubsetLyapunov
import Theorems.hex_db.hex_bf.Thm_FocusSetRB_lemma_11
import Theorems.hex_02.hex_81.Thm_FocusSetRB_lemma_1

open FocusSetRB Matrix Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma muStar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) :
    0 ≤ muStar y s :=
  add_nonneg (hy0 s false) (hy0 s true)

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  simpa [muStar, Fintype.sum_bool, add_comm] using hF.2.2.1

private lemma Ppi_nonneg (M : SingleArmMDP S) {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a) (s s' : S) : 0 ≤ Ppi M y s s' := by
  unfold Ppi
  simp only [of_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (piBar_nonneg hy0 s a) (M.P_nonneg s a s')

private lemma Ppi_row_sum (M : SingleArmMDP S) (y : S → Bool → ℝ) (s : S) :
    ∑ s', Ppi M y s s' = 1 := by
  unfold Ppi
  simp only [of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.P_sum_one, mul_one]
  exact piBar_sum_one s

private lemma lamW_bddAbove (M : SingleArmMDP S) (y : S → Bool → ℝ) :
    BddAbove (Set.range fun u : {u : S → ℝ // ∑ s, u s ^ 2 = 1} => u.1 ⬝ᵥ (W M y *ᵥ u.1)) := by
  refine ⟨∑ s, ∑ t, |W M y s t|, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have hu1 : ∀ s, |u s| ≤ 1 := by
    intro s
    have hsq : u s ^ 2 ≤ 1 := by
      calc u s ^ 2 ≤ ∑ t, u t ^ 2 :=
            Finset.single_le_sum (fun t _ => sq_nonneg (u t)) (Finset.mem_univ s)
        _ = 1 := hu
    have h1 : |u s| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (u s)]
  calc u ⬝ᵥ (W M y *ᵥ u)
      = ∑ s, ∑ t, u s * (W M y s t * u t) := by simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ s, ∑ t, |u s * (W M y s t * u t)| :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => le_abs_self _
    _ ≤ ∑ s, ∑ t, |W M y s t| := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |W M y s t| * |u t| ≤ |W M y s t| :=
          mul_le_of_le_one_right (abs_nonneg _) (hu1 t)
        have h2 : |u s| * (|W M y s t| * |u t|) ≤ |W M y s t| * |u t| :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hu1 s)
        linarith

private lemma one_le_lamW [Nonempty S] (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u)) :
    1 ≤ lamW M y := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  let e : S → ℝ := Pi.single s0 1
  have he_sq : ∑ s, e s ^ 2 = 1 := by simp [e, Pi.single_apply]
  have he_dot : e ⬝ᵥ e = 1 := by simp [dotProduct, e, Pi.single_apply]
  calc (1 : ℝ)
      = e ⬝ᵥ e := he_dot.symm
    _ ≤ e ⬝ᵥ (W M y *ᵥ e) := hge1 e
    _ ≤ lamW M y := le_ciSup (lamW_bddAbove M y) ⟨e, he_sq⟩

private lemma quad_le_lamW [Nonempty S] (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (u : S → ℝ) : u ⬝ᵥ (W M y *ᵥ u) ≤ lamW M y * (u ⬝ᵥ u) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < u ⬝ᵥ u := by
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hu
      calc 0 < u s * u s := mul_self_pos.mpr hs
        _ ≤ ∑ t, u t * u t :=
            Finset.single_le_sum (fun t _ => mul_self_nonneg (u t)) (Finset.mem_univ s)
    set r : ℝ := Real.sqrt (u ⬝ᵥ u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hpos.le
    let u0 : S → ℝ := r⁻¹ • u
    have hu0_sq : ∑ s, u0 s ^ 2 = 1 := by
      have hsum_sq : ∑ s, u s ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
      simp only [u0, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsum_sq, ← hr_sq]
      field_simp [hr_pos.ne']
    have hle : u0 ⬝ᵥ (W M y *ᵥ u0) ≤ lamW M y :=
      le_ciSup (lamW_bddAbove M y) ⟨u0, hu0_sq⟩
    have hscale : u0 ⬝ᵥ (W M y *ᵥ u0) = (r ^ 2)⁻¹ * (u ⬝ᵥ (W M y *ᵥ u)) := by
      simp only [u0, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hscale, hr_sq, inv_mul_le_iff₀ hpos] at hle
    linarith

private lemma quad_nonneg {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u)) (u : S → ℝ) :
    0 ≤ u ⬝ᵥ (W M y *ᵥ u) :=
  le_trans (Finset.sum_nonneg fun s _ => mul_self_nonneg (u s)) (hge1 u)

private lemma normW_smul_nonneg (M : SingleArmMDP S) (y : S → Bool → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (u : S → ℝ) :
    normW M y (c • u) = c * normW M y u := by
  unfold normW
  have h : (c • u) ⬝ᵥ (W M y *ᵥ (c • u)) = c ^ 2 * (u ⬝ᵥ (W M y *ᵥ u)) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma normW_neg (M : SingleArmMDP S) (y : S → Bool → ℝ) (u : S → ℝ) :
    normW M y (-u) = normW M y u := by
  unfold normW
  have h : (-u) ⬝ᵥ (W M y *ᵥ (-u)) = u ⬝ᵥ (W M y *ᵥ u) := by
    simp [mulVec_neg]
  rw [h]

private lemma normW_add_le {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hpos : (W M y).PosDef) (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u))
    (u v : S → ℝ) :
    normW M y (u + v) ≤ normW M y u + normW M y v := by
  have hsymm : (W M y)ᵀ = W M y := by
    ext i j
    have h := congr_fun (congr_fun hpos.isHermitian j) i
    simpa [conjTranspose_apply, transpose_apply] using h.symm
  have hbilin_symm : ∀ a b : S → ℝ, a ⬝ᵥ (W M y *ᵥ b) = b ⬝ᵥ (W M y *ᵥ a) := by
    intro a b
    calc a ⬝ᵥ (W M y *ᵥ b)
        = (a ᵥ* W M y) ⬝ᵥ b := dotProduct_mulVec a (W M y) b
      _ = b ⬝ᵥ (a ᵥ* W M y) := dotProduct_comm _ _
      _ = b ⬝ᵥ ((W M y)ᵀ *ᵥ a) := by rw [← mulVec_transpose]
      _ = b ⬝ᵥ (W M y *ᵥ a) := by rw [hsymm]
  have hB : ∀ a b : S → ℝ,
      (a + b) ⬝ᵥ (W M y *ᵥ (a + b)) =
        a ⬝ᵥ (W M y *ᵥ a) + 2 * (a ⬝ᵥ (W M y *ᵥ b)) + b ⬝ᵥ (W M y *ᵥ b) := by
    intro a b
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hbilin_symm b a]
    ring
  have hcs : u ⬝ᵥ (W M y *ᵥ v) ≤ normW M y u * normW M y v := by
    have ha := quad_nonneg hge1 u
    have hb := quad_nonneg hge1 v
    have hdisc : (u ⬝ᵥ (W M y *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (W M y *ᵥ u)) * (v ⬝ᵥ (W M y *ᵥ v)) := by
      by_cases hvb : v ⬝ᵥ (W M y *ᵥ v) = 0
      · have hv0 : v = 0 := by
          by_contra hne
          have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hne
          simp only [star_trivial] at hlt
          linarith
        simp [hv0]
      · have hvb_pos : 0 < v ⬝ᵥ (W M y *ᵥ v) := lt_of_le_of_ne hb (Ne.symm hvb)
        set t : ℝ := -(u ⬝ᵥ (W M y *ᵥ v)) / (v ⬝ᵥ (W M y *ᵥ v))
        have h0 : 0 ≤ (u + t • v) ⬝ᵥ (W M y *ᵥ (u + t • v)) := quad_nonneg hge1 (u + t • v)
        rw [hB u (t • v)] at h0
        have h1 : u ⬝ᵥ (W M y *ᵥ (t • v)) = t * (u ⬝ᵥ (W M y *ᵥ v)) := by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
        have h2 : (t • v) ⬝ᵥ (W M y *ᵥ (t • v)) = t ^ 2 * (v ⬝ᵥ (W M y *ᵥ v)) := by
          rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [h1, h2] at h0
        have h3 : 0 ≤ (u ⬝ᵥ (W M y *ᵥ u)) * (v ⬝ᵥ (W M y *ᵥ v)) - (u ⬝ᵥ (W M y *ᵥ v)) ^ 2 := by
          have := mul_nonneg h0 hvb_pos.le
          have hcalc : (u ⬝ᵥ (W M y *ᵥ u) + 2 * (t * (u ⬝ᵥ (W M y *ᵥ v))) +
              t ^ 2 * (v ⬝ᵥ (W M y *ᵥ v))) * (v ⬝ᵥ (W M y *ᵥ v)) =
              (u ⬝ᵥ (W M y *ᵥ u)) * (v ⬝ᵥ (W M y *ᵥ v)) - (u ⬝ᵥ (W M y *ᵥ v)) ^ 2 := by
            dsimp [t]; field_simp [hvb_pos.ne']; ring
          linarith
        linarith
    have hsq : (normW M y u * normW M y v) ^ 2 = (u ⬝ᵥ (W M y *ᵥ u)) * (v ⬝ᵥ (W M y *ᵥ v)) := by
      rw [mul_pow, normW, normW, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hrhs : 0 ≤ normW M y u * normW M y v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsq_le : (normW M y (u + v)) ^ 2 ≤ (normW M y u + normW M y v) ^ 2 := by
    rw [normW, Real.sq_sqrt (quad_nonneg hge1 (u + v)), hB u v]
    have ha := quad_nonneg hge1 u
    have hb := quad_nonneg hge1 v
    have h1 : (normW M y u) ^ 2 = u ⬝ᵥ (W M y *ᵥ u) := Real.sq_sqrt ha
    have h2 : (normW M y v) ^ 2 = v ⬝ᵥ (W M y *ᵥ v) := Real.sq_sqrt hb
    nlinarith
  have h_lhs : 0 ≤ normW M y (u + v) := Real.sqrt_nonneg _
  have h_rhs : 0 ≤ normW M y u + normW M y v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma abs_normW_sub_le {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hpos : (W M y).PosDef) (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u))
    (u v : S → ℝ) :
    |normW M y u - normW M y v| ≤ normW M y (u - v) := by
  have h1 : normW M y u ≤ normW M y v + normW M y (u - v) := by
    have : u = v + (u - v) := by abel
    conv_lhs => rw [this]
    exact normW_add_le hpos hge1 v (u - v)
  have h2 : normW M y v ≤ normW M y u + normW M y (u - v) := by
    have : v = u + (-(u - v)) := by abel
    conv_lhs => rw [this]
    have := normW_add_le hpos hge1 u (-(u - v))
    rwa [normW_neg] at this
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma normW_le_sqrt_lamW_l1 [Nonempty S] (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u)) (u : S → ℝ) :
    normW M y u ≤ Real.sqrt (lamW M y) * ∑ s, |u s| := by
  have hlam : 0 ≤ lamW M y := le_trans (by norm_num) (one_le_lamW M y hge1)
  have huu : u ⬝ᵥ u ≤ (∑ s, |u s|) ^ 2 := by
    calc u ⬝ᵥ u
        = ∑ s, |u s| ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sq_abs, sq]
      _ ≤ (∑ s, |u s|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun s _ => abs_nonneg (u s)
  have hq : u ⬝ᵥ (W M y *ᵥ u) ≤ lamW M y * (∑ s, |u s|) ^ 2 :=
    le_trans (quad_le_lamW M y u) (mul_le_mul_of_nonneg_left huu hlam)
  have hsq : (normW M y u) ^ 2 ≤ (Real.sqrt (lamW M y) * ∑ s, |u s|) ^ 2 := by
    rw [normW, Real.sq_sqrt (quad_nonneg hge1 u), mul_pow, Real.sq_sqrt hlam]
    exact hq
  have h1 : 0 ≤ normW M y u := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (lamW M y) * ∑ s, |u s| :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  nlinarith

private lemma sum_scaledCount {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) :
    ∑ s : S, scaledCount x D s = frac D := by
  simp only [scaledCount, frac, ← Finset.sum_div]
  congr 1
  have hcard : ∑ s : S, (D.filter fun i => x i = s).card = D.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := x) (s := D) (t := Finset.univ)
      (fun i _ => Finset.mem_univ (x i))
    exact this.symm
  exact_mod_cast hcard

private lemma scaledCount_nonneg {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    0 ≤ scaledCount x D s := by
  unfold scaledCount
  positivity

private lemma scaledCount_sub {N : ℕ} (x : Fin N → S) {D D' : Finset (Fin N)} (hDD' : D ⊆ D')
    (s : S) :
    scaledCount x D' s - scaledCount x D s = scaledCount x (D' \ D) s := by
  simp only [scaledCount, ← sub_div]
  congr 1
  have hdisj : Disjoint (D.filter fun i => x i = s) ((D' \ D).filter fun i => x i = s) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff
  have hunion : (D.filter fun i => x i = s) ∪ ((D' \ D).filter fun i => x i = s) =
      D'.filter fun i => x i = s := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hi, hxi⟩ | ⟨⟨hi, _⟩, hxi⟩)
      · exact ⟨hDD' hi, hxi⟩
      · exact ⟨hi, hxi⟩
    · rintro ⟨hi, hxi⟩
      by_cases hD : i ∈ D
      · exact Or.inl ⟨hD, hxi⟩
      · exact Or.inr ⟨⟨hi, hD⟩, hxi⟩
  have hcard : (D'.filter fun i => x i = s).card =
      (D.filter fun i => x i = s).card + ((D' \ D).filter fun i => x i = s).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcardR : ((D'.filter fun i => x i = s).card : ℝ) =
      ((D.filter fun i => x i = s).card : ℝ) + (((D' \ D).filter fun i => x i = s).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma frac_sub {N : ℕ} {D D' : Finset (Fin N)} (hDD' : D ⊆ D') :
    frac D' - frac D = frac (D' \ D) := by
  simp only [frac, ← sub_div]
  congr 1
  have hcard : D'.card = D.card + (D' \ D).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hDD']
  have hcardR : (D'.card : ℝ) = (D.card : ℝ) + ((D' \ D).card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma scaledCount_eq_sum_ind {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    scaledCount x D s = ∑ i ∈ D, if x i = s then (1 : ℝ) / N else 0 := by
  simp [scaledCount, Finset.sum_ite, div_eq_mul_inv]

private lemma scaledCount_vecMul_Ppi {N : ℕ} (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    (scaledCount x D ᵥ* Ppi M y) s = ∑ i ∈ D, Ppi M y (x i) s / N := by
  simp only [vecMul, dotProduct, scaledCount_eq_sum_ind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_div_mul_eq_div]

private lemma sum_prod_single {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) (i : ι) (f : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∑ a, q i a * f a := by
  let F : ι → α → ℝ := fun k a => q k a * if k = i then f a else 1
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a = if k = i then ∑ a, q i a * f a else 1 := by
    intro k
    dsimp [F]
    split_ifs with h
    · subst h; rfl
    · simp [hq k]
  simp_rw [hfactor]
  simp

private lemma sum_prod_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) {i j : ι} (hij : i ≠ j) (f g : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) =
      (∑ a, q i a * f a) * (∑ a, q j a * g a) := by
  let F : ι → α → ℝ := fun k a => q k a * (if k = i then f a else 1) * (if k = j then g a else 1)
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a =
        if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1 := by
    intro k
    dsimp [F]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj, hq k]
  simp_rw [hfactor]
  have hprod : ∏ k : ι, (if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1) =
      (∑ a, q i a * f a) * (∑ a, q j a * g a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj_mem]
    have hji : j ≠ i := hij.symm
    simp only [hji, ↓reduceIte]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest, mul_one]
  exact hprod

private lemma expected_l2_noise_le {N : ℕ} (hN : 1 ≤ N)
    (M : SingleArmMDP S) {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (D : Finset (Fin N)) (aOut : Fin N → Bool) :
    ∑ Ahat, idealLaw y x Ahat *
      ∑ x', stepProb M x (followOn D Ahat aOut) x' *
        ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
          (scaledCount x' D - scaledCount x D ᵥ* Ppi M y)) ≤
      4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let q : Fin N → S → ℝ := fun i s' =>
    ∑ a : Bool, piBar y (x i) a * M.P (x i) (if i ∈ D then a else aOut i) s'
  have hq_nonneg : ∀ i s', 0 ≤ q i s' := fun i s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg (piBar_nonneg hy0 (x i) a) (M.P_nonneg _ _ _)
  have hq_sum : ∀ i, ∑ s', q i s' = 1 := by
    intro i
    simp only [q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.P_sum_one, mul_one]
    exact piBar_sum_one (x i)
  have hq_D : ∀ i ∈ D, ∀ s', q i s' = Ppi M y (x i) s' := by
    intro i hi s'
    simp [q, hi, Ppi]
  have hmarg : ∀ x' : Fin N → S,
      ∑ Ahat, idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x' = ∏ i, q i (x' i) := by
    intro x'
    have hprod : ∀ Ahat : Fin N → Bool,
        idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x' =
          ∏ i, (piBar y (x i) (Ahat i) * M.P (x i) (if i ∈ D then Ahat i else aOut i) (x' i)) := by
      intro Ahat
      simp only [idealLaw, stepProb, followOn, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    exact (Fintype.prod_sum fun i a =>
      piBar y (x i) a * M.P (x i) (if i ∈ D then a else aOut i) (x' i)).symm
  let Z : Fin N → S → S → ℝ := fun i s' s =>
    (if s' = s then (1 : ℝ) / N else 0) - Ppi M y (x i) s / N
  have hdiff_eq : ∀ (x' : Fin N → S) (s : S),
      (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) s = ∑ i ∈ D, Z i (x' i) s := by
    intro x' s
    simp only [Pi.sub_apply, scaledCount_eq_sum_ind, scaledCount_vecMul_Ppi,
      ← Finset.sum_sub_distrib, Z]
  have hmean0 : ∀ i ∈ D, ∀ s : S, ∑ s' : S, q i s' * Z i s' s = 0 := by
    intro i hi s
    simp only [Z, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hq_sum i, one_mul, hq_D i hi s,
      mul_one_div, sub_self]
  have hLHS :
      ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' *
          ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
            (scaledCount x' D - scaledCount x D ᵥ* Ppi M y)) =
      ∑ s : S, ∑ i ∈ D, ∑ s' : S, q i s' * (Z i s' s) ^ 2 := by
    calc ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
              (scaledCount x' D - scaledCount x D ᵥ* Ppi M y))
        = ∑ x', (∑ Ahat, idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x') *
            ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
              (scaledCount x' D - scaledCount x D ᵥ* Ppi M y)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Ahat _ => by ring
      _ = ∑ x' : Fin N → S, (∏ k, q k (x' k)) * ∑ s : S, (∑ i ∈ D, Z i (x' i) s) ^ 2 := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [hmarg x']
            congr 1
            simp only [dotProduct, hdiff_eq, sq]
      _ = ∑ s : S, ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (∑ i ∈ D, Z i (x' i) s) ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ s : S, ∑ i ∈ D, ∑ j ∈ D,
            ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hexp : ∀ x' : Fin N → S,
                (∏ k, q k (x' k)) * (∑ i ∈ D, Z i (x' i) s) ^ 2 =
                  ∑ i ∈ D, ∑ j ∈ D, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) := by
              intro x'
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s : S, ∑ i ∈ D, ∑ s' : S, q i s' * (Z i s' s) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.add_sum_erase _ _ hi]
            have hzero : ∑ j ∈ D.erase i,
                ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hjD : j ∈ D := (Finset.mem_erase.mp hj).2
              rw [sum_prod_pair q hq_sum hji.symm (fun a => Z i a s) (fun a => Z j a s),
                hmean0 i hi s, zero_mul]
            rw [hzero, add_zero]
            simp_rw [← sq]
            exact sum_prod_single q hq_sum i (fun a => (Z i a s) ^ 2)
  rw [hLHS, Finset.sum_comm]
  have hsingle : ∀ i ∈ D, ∑ s : S, ∑ s' : S, q i s' * (Z i s' s) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
    intro i hi
    rw [Finset.sum_comm]
    calc ∑ s' : S, ∑ s : S, q i s' * (Z i s' s) ^ 2
        = ∑ s' : S, q i s' * ∑ s : S, (Z i s' s) ^ 2 := by simp_rw [← Finset.mul_sum]
      _ ≤ ∑ s' : S, q i s' * (4 / (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (hq_nonneg i s')
          have hl1 : ∑ s : S, |Z i s' s| ≤ 2 / (N : ℝ) := by
            calc ∑ s : S, |Z i s' s|
                ≤ ∑ s : S, (|if s' = s then (1 : ℝ) / N else 0| + |Ppi M y (x i) s / N|) :=
                  Finset.sum_le_sum fun s _ => abs_sub _ _
              _ = (∑ s : S, if s' = s then (1 : ℝ) / N else 0) +
                    ∑ s : S, Ppi M y (x i) s / N := by
                  rw [Finset.sum_add_distrib]
                  congr 1
                  · refine Finset.sum_congr rfl fun s _ => ?_
                    split_ifs <;> simp [abs_of_nonneg, hN_pos.le]
                  · refine Finset.sum_congr rfl fun s _ =>
                      abs_of_nonneg (div_nonneg (Ppi_nonneg M hy0 (x i) s) hN_pos.le)
              _ = 1 / (N : ℝ) + 1 / (N : ℝ) := by
                  simp [Finset.sum_ite_eq, ← Finset.sum_div, Ppi_row_sum]
              _ = 2 / (N : ℝ) := by ring
          calc ∑ s : S, (Z i s' s) ^ 2
              = ∑ s : S, |Z i s' s| ^ 2 := Finset.sum_congr rfl fun s _ => (sq_abs _).symm
            _ ≤ (∑ s : S, |Z i s' s|) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun s _ => abs_nonneg _
            _ ≤ (2 / (N : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2
            _ = 4 / (N : ℝ) ^ 2 := by ring
      _ = 4 / (N : ℝ) ^ 2 := by rw [← Finset.sum_mul, hq_sum i, one_mul]
  calc ∑ i ∈ D, ∑ s : S, ∑ s' : S, q i s' * (Z i s' s) ^ 2
      ≤ ∑ _i ∈ D, (4 / (N : ℝ) ^ 2) := Finset.sum_le_sum hsingle
    _ = (D.card : ℝ) * (4 / (N : ℝ) ^ 2) := by simp
    _ ≤ (N : ℝ) * (4 / (N : ℝ) ^ 2) := by
        have hDN : (D.card : ℝ) ≤ (N : ℝ) := by
          have : D.card ≤ Fintype.card (Fin N) := Finset.card_le_univ D
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        exact mul_le_mul_of_nonneg_right hDN (by positivity)
    _ = 4 / (N : ℝ) := by field_simp [hN_pos.ne']

private lemma idealLaw_nonneg {N : ℕ} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (Ahat : Fin N → Bool) : 0 ≤ idealLaw y x Ahat :=
  Finset.prod_nonneg fun i _ => piBar_nonneg hy0 (x i) (Ahat i)

private lemma idealLaw_sum_one {N : ℕ} (y : S → Bool → ℝ) (x : Fin N → S) :
    ∑ Ahat, idealLaw y x Ahat = 1 := by
  unfold idealLaw
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => piBar_sum_one (x i)

private lemma stepProb_nonneg {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool)
    (x' : Fin N → S) : 0 ≤ stepProb M x A x' :=
  Finset.prod_nonneg fun i _ => M.P_nonneg (x i) (A i) (x' i)

private lemma stepProb_sum_one {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool) :
    ∑ x', stepProb M x A x' = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => M.P_sum_one (x i) (A i)

private lemma drift_part [Nonempty S] {M : SingleArmMDP S} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S) (D : Finset (Fin N)) (aOut : Fin N → Bool) :
    ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' * hW M y x' D ≤
      (1 - 1 / (2 * lamW M y)) * hW M y x D + 2 * Real.sqrt (lamW M y) / Real.sqrt N := by
  obtain ⟨_, hpos, hge1⟩ := FocusSetRB.lemma_11 M hα0 hα1 hy hU
  have hF := hy.1
  have hy0 := hF.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlam1 : 1 ≤ lamW M y := one_le_lamW M y hge1
  have hlam0 : 0 ≤ lamW M y := by linarith
  have hcontract :
      normW M y (scaledCount x D ᵥ* Ppi M y - frac D • muStar y) ≤
        (1 - 1 / (2 * lamW M y)) * hW M y x D := by
    by_cases hD : D = ∅
    · subst hD
      have hsc0 : scaledCount x ∅ = 0 := by ext s; simp [scaledCount]
      have hfr0 : frac (∅ : Finset (Fin N)) = 0 := by simp [frac]
      simp [hW, hsc0, hfr0, normW]
    · have hDpos : 0 < frac D := by
        unfold frac
        have hcard : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
        exact div_pos (by exact_mod_cast hcard) hN_pos
      let v : S → ℝ := (frac D)⁻¹ • scaledCount x D
      have hv0 : ∀ s, 0 ≤ v s := fun s => mul_nonneg (inv_nonneg.mpr hDpos.le) (scaledCount_nonneg x D s)
      have hv1 : ∑ s, v s = 1 := by
        simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_scaledCount,
          inv_mul_cancel₀ hDpos.ne']
      have h1 := FocusSetRB.lemma_1 M hα0 hα1 hy hU v hv0 hv1
      have hscaled := mul_le_mul_of_nonneg_left h1 hDpos.le
      have hL : frac D * normW M y (v ᵥ* Ppi M y - muStar y) =
          normW M y (scaledCount x D ᵥ* Ppi M y - frac D • muStar y) := by
        rw [← normW_smul_nonneg M y hDpos.le]
        congr 1
        ext s
        simp only [v, smul_vecMul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
      have hR : frac D * normW M y (v - muStar y) = hW M y x D := by
        rw [← normW_smul_nonneg M y hDpos.le]
        unfold hW
        congr 1
        ext s
        simp only [v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
      rw [hL] at hscaled
      calc normW M y (scaledCount x D ᵥ* Ppi M y - frac D • muStar y)
          ≤ frac D * ((1 - 1 / (2 * lamW M y)) * normW M y (v - muStar y)) := hscaled
        _ = (1 - 1 / (2 * lamW M y)) * (frac D * normW M y (v - muStar y)) := by ring
        _ = (1 - 1 / (2 * lamW M y)) * hW M y x D := by rw [hR]
  have hpoint : ∀ x' : Fin N → S,
      hW M y x' D ≤
        normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
          (1 - 1 / (2 * lamW M y)) * hW M y x D := by
    intro x'
    have hsplit : (fun s => scaledCount x' D s - frac D * muStar y s) =
        (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
          (scaledCount x D ᵥ* Ppi M y - frac D • muStar y) := by
      ext s; simp
    calc hW M y x' D
        = normW M y ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
            (scaledCount x D ᵥ* Ppi M y - frac D • muStar y)) := by unfold hW; rw [hsplit]
      _ ≤ normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
            normW M y (scaledCount x D ᵥ* Ppi M y - frac D • muStar y) :=
          normW_add_le hpos hge1 _ _
      _ ≤ normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
            (1 - 1 / (2 * lamW M y)) * hW M y x D := by linarith
  have hnoise_exp :
      ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' *
          normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ≤
        2 * Real.sqrt (lamW M y) / Real.sqrt N := by
    let w : (Fin N → Bool) × (Fin N → S) → ℝ := fun p =>
      idealLaw y x p.1 * stepProb M x (followOn D p.1 aOut) p.2
    let f : (Fin N → Bool) × (Fin N → S) → ℝ := fun p =>
      normW M y (scaledCount p.2 D - scaledCount x D ᵥ* Ppi M y)
    have hw_nn : ∀ p, 0 ≤ w p := fun p =>
      mul_nonneg (idealLaw_nonneg hy0 x p.1) (stepProb_nonneg M x _ p.2)
    have hw_sum : ∑ p, w p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [w, ← Finset.mul_sum, stepProb_sum_one, mul_one]
      exact idealLaw_sum_one y x
    have hLHS_eq :
        ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) =
          ∑ p, w p * f p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun Ahat _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => by simp only [w, f]; ring
    have hcs : (∑ p, w p * f p) ^ 2 ≤ ∑ p, w p * (f p) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * f p)
      have h1 : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * f p) = w p * f p := by
        intro p
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
      have h2 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nn p)
      have h3 : ∀ p, (Real.sqrt (w p) * f p) ^ 2 = w p * (f p) ^ 2 := by
        intro p; rw [mul_pow, Real.sq_sqrt (hw_nn p)]
      simp_rw [h1, h2, h3, hw_sum, one_mul] at h
      exact h
    have hsq_bound : ∑ p, w p * (f p) ^ 2 ≤ 4 * lamW M y / (N : ℝ) := by
      have hpt : ∀ p, (f p) ^ 2 ≤ lamW M y *
          ((scaledCount p.2 D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
            (scaledCount p.2 D - scaledCount x D ᵥ* Ppi M y)) := by
        intro p
        dsimp [f]
        rw [normW, Real.sq_sqrt (quad_nonneg hge1 _)]
        exact quad_le_lamW M y _
      calc ∑ p, w p * (f p) ^ 2
          ≤ ∑ p, w p * (lamW M y *
              ((scaledCount p.2 D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
                (scaledCount p.2 D - scaledCount x D ᵥ* Ppi M y))) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) (hw_nn p)
        _ = lamW M y *
            (∑ Ahat, idealLaw y x Ahat *
              ∑ x', stepProb M x (followOn D Ahat aOut) x' *
                ((scaledCount x' D - scaledCount x D ᵥ* Ppi M y) ⬝ᵥ
                  (scaledCount x' D - scaledCount x D ᵥ* Ppi M y))) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Ahat _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => by dsimp [w]; ring
        _ ≤ lamW M y * (4 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (expected_l2_noise_le hN M hy0 x D aOut) hlam0
        _ = 4 * lamW M y / (N : ℝ) := by ring
    rw [hLHS_eq]
    have hsq_final : (∑ p, w p * f p) ^ 2 ≤ (2 * Real.sqrt (lamW M y) / Real.sqrt N) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hlam0, Real.sq_sqrt hN_pos.le]
      norm_num
      exact le_trans hcs hsq_bound
    have h_lhs_nn : 0 ≤ ∑ p, w p * f p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hw_nn p) (Real.sqrt_nonneg _)
    have h_rhs_nn : 0 ≤ 2 * Real.sqrt (lamW M y) / Real.sqrt N := by positivity
    nlinarith
  calc ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' * hW M y x' D
      ≤ ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            (normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y) +
              (1 - 1 / (2 * lamW M y)) * hW M y x D) := by
          refine Finset.sum_le_sum fun Ahat _ =>
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (hpoint x') (stepProb_nonneg M x _ x'))
              (idealLaw_nonneg hy0 x Ahat)
    _ = (∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            normW M y (scaledCount x' D - scaledCount x D ᵥ* Ppi M y)) +
        (1 - 1 / (2 * lamW M y)) * hW M y x D := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stepProb_sum_one, one_mul,
            mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, idealLaw_sum_one, one_mul]
    _ ≤ (1 - 1 / (2 * lamW M y)) * hW M y x D + 2 * Real.sqrt (lamW M y) / Real.sqrt N := by
          linarith

private lemma dist_dom_part [Nonempty S] {M : SingleArmMDP S} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) :
    1 / Real.sqrt (Fintype.card S) * l1Dev y x D ≤ hW M y x D := by
  obtain ⟨_, _, hge1⟩ := FocusSetRB.lemma_11 M hα0 hα1 hy hU
  let u : S → ℝ := fun s => scaledCount x D s - frac D * muStar y s
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hcs : (∑ s : S, |u s|) ^ 2 ≤ (Fintype.card S : ℝ) * (u ⬝ᵥ u) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s : S => |u s|)
    simpa [dotProduct, sq_abs, sq] using h
  have hsq : (1 / Real.sqrt (Fintype.card S) * l1Dev y x D) ^ 2 ≤ (hW M y x D) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hcard_pos.le, hW, normW,
      Real.sq_sqrt (quad_nonneg hge1 u)]
    have h1 : (Fintype.card S : ℝ)⁻¹ * (l1Dev y x D) ^ 2 ≤ u ⬝ᵥ u := by
      rw [inv_mul_le_iff₀ hcard_pos]
      exact hcs
    exact le_trans h1 (hge1 u)
  have h_lhs_nn : 0 ≤ 1 / Real.sqrt (Fintype.card S) * l1Dev y x D := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h_rhs_nn : 0 ≤ hW M y x D := Real.sqrt_nonneg _
  nlinarith

private lemma lip_part [Nonempty S] {M : SingleArmMDP S} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (x : Fin N → S) (D D' : Finset (Fin N)) (hDD' : D ⊆ D') :
    |hW M y x D - hW M y x D'| ≤ 2 * Real.sqrt (lamW M y) * (frac D' - frac D) := by
  obtain ⟨_, hpos, hge1⟩ := FocusSetRB.lemma_11 M hα0 hα1 hy hU
  have hF := hy.1
  have hy0 := hF.2.2.2
  let u : S → ℝ := fun s => scaledCount x D s - frac D * muStar y s
  let v : S → ℝ := fun s => scaledCount x D' s - frac D' * muStar y s
  have huv : v - u = scaledCount x (D' \ D) - frac (D' \ D) • muStar y := by
    ext s
    simp only [u, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := scaledCount_sub x hDD' s
    have h2 := frac_sub hDD'
    rw [← h1, ← h2]
    ring
  have hfr_nn : 0 ≤ frac (D' \ D) := by unfold frac; positivity
  calc |hW M y x D - hW M y x D'|
      = |normW M y v - normW M y u| := by rw [abs_sub_comm]; rfl
    _ ≤ normW M y (v - u) := abs_normW_sub_le hpos hge1 v u
    _ = normW M y (scaledCount x (D' \ D) + (-(frac (D' \ D) • muStar y))) := by
        rw [huv, sub_eq_add_neg]
    _ ≤ normW M y (scaledCount x (D' \ D)) + normW M y (-(frac (D' \ D) • muStar y)) :=
        normW_add_le hpos hge1 _ _
    _ = normW M y (scaledCount x (D' \ D)) + frac (D' \ D) * normW M y (muStar y) := by
        rw [normW_neg, normW_smul_nonneg M y hfr_nn]
    _ ≤ Real.sqrt (lamW M y) * (∑ s, |scaledCount x (D' \ D) s|) +
          frac (D' \ D) * (Real.sqrt (lamW M y) * ∑ s, |muStar y s|) := by
        refine add_le_add (normW_le_sqrt_lamW_l1 M y hge1 _) ?_
        exact mul_le_mul_of_nonneg_left (normW_le_sqrt_lamW_l1 M y hge1 _) hfr_nn
    _ = Real.sqrt (lamW M y) * frac (D' \ D) + frac (D' \ D) * (Real.sqrt (lamW M y) * 1) := by
        have h1 : ∑ s, |scaledCount x (D' \ D) s| = frac (D' \ D) := by
          rw [Finset.sum_congr rfl fun s _ => abs_of_nonneg (scaledCount_nonneg x (D' \ D) s)]
          exact sum_scaledCount x (D' \ D)
        have h2 : ∑ s, |muStar y s| = 1 := by
          rw [Finset.sum_congr rfl fun s _ => abs_of_nonneg (muStar_nonneg hy0 s)]
          exact muStar_sum_one hF
        rw [h1, h2]
    _ = 2 * Real.sqrt (lamW M y) * (frac D' - frac D) := by
        rw [frac_sub hDD']; ring

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S) (D D' : Finset (Fin N)) (hDD' : D ⊆ D') :
    (∀ aOut : Fin N → Bool,
      ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' * hW M y x' D ≤
        (1 - 1 / (2 * lamW M y)) * hW M y x D + 2 * Real.sqrt (lamW M y) / Real.sqrt N) ∧
    1 / Real.sqrt (Fintype.card S) * l1Dev y x D ≤ hW M y x D ∧
    |hW M y x D - hW M y x D'| ≤ 2 * Real.sqrt (lamW M y) * (frac D' - frac D) ∧
    IsSubsetLyapunov (N := N) M y Set.univ (hW M y) (1 - 1 / (2 * lamW M y)) (2 * Real.sqrt (lamW M y))
      (1 / Real.sqrt (Fintype.card S)) (2 * Real.sqrt (lamW M y)) := by
  obtain ⟨_, _, hge1⟩ := FocusSetRB.lemma_11 M hα0 hα1 hy hU
  have hlam1 : 1 ≤ lamW M y := one_le_lamW M y hge1
  have hlam_pos : 0 < lamW M y := by linarith
  have hsqrt_lam_pos : 0 < Real.sqrt (lamW M y) := Real.sqrt_pos.mpr hlam_pos
  have hrho_pos : 0 < 1 - 1 / (2 * lamW M y) := by
    have : 1 / (2 * lamW M y) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hrho_lt : 1 - 1 / (2 * lamW M y) < 1 := by
    have : 0 < 1 / (2 * lamW M y) := by positivity
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  refine ⟨fun aOut => drift_part hα0 hα1 hy hU hN x D aOut,
    dist_dom_part hα0 hα1 hy hU x D,
    lip_part hα0 hα1 hy hU x D D' hDD', ?_⟩
  refine ⟨?_, ⟨hrho_pos, hrho_lt, by positivity, fun E _ z aOut => drift_part hα0 hα1 hy hU hN z E aOut⟩,
    ⟨by positivity, fun E _ z => dist_dom_part hα0 hα1 hy hU z E⟩,
    ⟨by positivity, fun E _ E' _ hEE' z => by
      rw [abs_sub_comm]
      exact lip_part hα0 hα1 hy hU z E E' hEE'⟩⟩
  intro E _ z z' hzz'
  unfold hW
  congr 1
  ext s
  have hfilt : (E.filter fun i => z i = s) = (E.filter fun i => z' i = s) :=
    Finset.filter_congr fun i hi => by rw [hzz' i hi]
  simp [scaledCount, hfilt]
