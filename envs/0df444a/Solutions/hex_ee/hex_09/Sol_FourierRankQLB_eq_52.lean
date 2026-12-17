-- Prove2me | solution 1 for FourierRankQLB.eq_52
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:33:57.057193+00:00
-- url     : https://prove2.me/submissions/f4310377-41d6-4b2d-94f3-27de30b85ce9

import Mathlib
import Definitions.hex_7e.hex_3c.Def_FourierRankQLB_hardBody
import Definitions.hex_10.hex_50.Def_FourierRankQLB_supportFn
import Definitions.hex_f1.hex_e0.Def_FourierRankQLB_padObj
import Definitions.hex_29.hex_a6.Def_FourierRankQLB_Zstat

open Matrix

namespace FourierRankQLB.Aux52

open FourierRankQLB

theorem sum_trunc {n d : ℕ} (hd : d ≤ n) (F : Fin n → ℝ) (hF : ∀ i : Fin n, d ≤ i.1 → F i = 0) :
    ∑ i, F i = ∑ k : Fin d, F (Fin.castLE hd k) := by
  classical
  have h1 : ∑ k : Fin d, F (Fin.castLE hd k) =
      ∑ i ∈ (Finset.univ.map (Fin.castLEEmb hd)), F i := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hF
  by_contra hlt
  push_neg at hlt
  apply hi
  rw [Finset.mem_map]
  exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; simp⟩

theorem a_bounds (d : ℕ) (hd : 1 ≤ d) : 0 < ad d ∧ ad d < 1 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < alpha / d := by unfold alpha; positivity
  have hx1 : alpha / d ≤ alpha := by
    rw [div_le_iff₀ hdpos]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have ha : 0 < alpha := by unfold alpha; positivity
    nlinarith
  have hxpi : alpha / d < Real.pi / 2 := by
    have : alpha < Real.pi / 2 := by unfold alpha; linarith [Real.pi_pos]
    linarith
  have hcos1 : Real.cos (alpha / d) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hx0
    rwa [Real.cos_zero] at this
  have hcos0 : 0 < Real.cos (alpha / d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  unfold ad gd
  constructor <;> linarith

end FourierRankQLB.Aux52

open FourierRankQLB FourierRankQLB.Aux52 in
theorem solution {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (Q : Od (dn n)) (v : Fin (dn n) → ℝ)
    (hv : v ⬝ᵥ v = 1) :
    supportFn (hardBody s Q) (padObj v) = s * √(v ⬝ᵥ ((AQ Q)⁻¹ *ᵥ v)) ∧
      Zstat Q v = √(ad (dn n) * dn n) / s * supportFn (hardBody s Q) (padObj v) := by
  classical
  have hdn : dn n ≤ n := by unfold dn; omega
  have hd1 : 1 ≤ dn n := by unfold dn; omega
  obtain ⟨ha0, ha1⟩ := a_bounds (dn n) hd1
  set a := ad (dn n) with ha
  set M : Matrix (Fin (dn n)) (Fin (dn n)) ℝ := (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ) with hM
  have hMorth : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin (dn n)) (R := ℝ)).mp Q.2
  set A : Matrix (Fin (dn n)) (Fin (dn n)) ℝ := AQ Q with hA
  -- the key formula for the quadratic form of `Abar`
  have key : ∀ Y : Fin n → ℝ,
      let u : Fin (dn n) → ℝ := fun k => Y (Fin.castLE hdn k)
      Y ⬝ᵥ (Abar Q *ᵥ Y) = (∑ i, Y i ^ 2) + (a - 1 / 2) * (u ⬝ᵥ u) + (1 / 2) * (u ⬝ᵥ (M *ᵥ u)) := by
    intro Y u
    let q2 : Fin n → Fin n → ℝ := fun i j =>
      if h : i.1 < (dn n) ∧ j.1 < (dn n) then M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0
    let c : Fin n → ℝ := fun i => if i.1 < (dn n) then 1 / 2 + a else 1
    have hAbar : ∀ i j, Abar Q i j = (if i = j then c i else 0) + (1 / 4) * (q2 i j + q2 j i) := by
      intro i j
      by_cases hi : i.1 < (dn n) <;> by_cases hj : j.1 < (dn n)
      · simp only [Abar, Matrix.of_apply, dif_pos (And.intro hi hj), AQ, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, q2,
          dif_pos (And.intro hj hi), c, if_pos hi, ← hM, ha, ad]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1, hi⟩ : Fin (dn n)) ≠ ⟨j.1, hj⟩ := by
            intro h; exact hij (Fin.ext (Fin.mk.inj_iff.mp h))
          simp [hij, hne]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [Abar, Matrix.of_apply, dif_neg (fun h : i.1 < dn n ∧ j.1 < dn n => hj h.2), q2,
          dif_neg (fun h : i.1 < (dn n) ∧ j.1 < (dn n) => hj h.2),
          dif_neg (fun h : j.1 < (dn n) ∧ i.1 < (dn n) => hj h.1), if_neg hij]
        ring
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [Abar, Matrix.of_apply, dif_neg (fun h : i.1 < dn n ∧ j.1 < dn n => hi h.1), q2,
          dif_neg (fun h : i.1 < (dn n) ∧ j.1 < (dn n) => hi h.1),
          dif_neg (fun h : j.1 < (dn n) ∧ i.1 < (dn n) => hi h.2), if_neg hij]
        ring
      · simp only [Abar, Matrix.of_apply, dif_neg (fun h : i.1 < dn n ∧ j.1 < dn n => hi h.1), q2,
          dif_neg (fun h : i.1 < (dn n) ∧ j.1 < (dn n) => hi h.1),
          dif_neg (fun h : j.1 < (dn n) ∧ i.1 < (dn n) => hi h.2), c, if_neg hi]
        split_ifs <;> ring
    have hq : ∑ i, Y i * ∑ j, q2 i j * Y j = u ⬝ᵥ (M *ᵥ u) := by
      rw [sum_trunc hdn]
      · simp only [dotProduct, mulVec, u]
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        rw [sum_trunc hdn]
        · apply Finset.sum_congr rfl
          intro l _
          simp [q2]
        · intro j hj
          simp [q2, show ¬ j.1 < (dn n) from by omega]
      · intro i hi
        simp [q2, show ¬ i.1 < (dn n) from by omega]
    have hq' : ∑ i, Y i * ∑ j, q2 j i * Y j = u ⬝ᵥ (M *ᵥ u) := by
      rw [← hq]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hc : ∑ i, Y i * ∑ j, (if i = j then c i else 0) * Y j =
        (∑ i, Y i ^ 2) + (a - 1 / 2) * (u ⬝ᵥ u) := by
      have h1 : ∀ i, Y i * ∑ j, (if i = j then c i else 0) * Y j =
          Y i ^ 2 + (a - 1 / 2) * (if i.1 < (dn n) then Y i ^ 2 else 0) := by
        intro i
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, c]
        split_ifs <;> ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      rw [sum_trunc hdn]
      · simp only [dotProduct, u]
        apply Finset.sum_congr rfl; intro k _
        simp [Fin.val_castLE, k.2]
        ring
      · intro i hi
        simp [show ¬ i.1 < (dn n) from by omega]
    have hsplit : Y ⬝ᵥ (Abar Q *ᵥ Y) =
        (∑ i, Y i * ∑ j, (if i = j then c i else 0) * Y j) +
          (1 / 4) * (∑ i, Y i * ∑ j, q2 i j * Y j) + (1 / 4) * (∑ i, Y i * ∑ j, q2 j i * Y j) := by
      simp only [dotProduct, mulVec, hAbar, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring_nf
    rw [hsplit, hc, hq, hq']
    ring
  -- the Cauchy–Schwarz type bound for the orthogonal matrix
  have hCS : ∀ u : Fin (dn n) → ℝ, |u ⬝ᵥ (M *ᵥ u)| ≤ u ⬝ᵥ u := by
    intro u
    set v := M *ᵥ u with hv
    have hvv : v ⬝ᵥ v = u ⬝ᵥ u := by
      rw [hv, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hMorth, one_mulVec]
    have hsq : ∀ w : Fin (dn n) → ℝ, 0 ≤ w ⬝ᵥ w := fun w =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    have h1 := hsq (u - v)
    have h2 := hsq (u + v)
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 h2
    rw [dotProduct_comm v u, hvv] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hsq : ∀ w : Fin (dn n) → ℝ, 0 ≤ w ⬝ᵥ w := fun w =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  -- the quadratic form of `A_Q`
  have hAform : ∀ u : Fin (dn n) → ℝ,
      u ⬝ᵥ (A *ᵥ u) = (1 / 2 + a) * (u ⬝ᵥ u) + (1 / 2) * (u ⬝ᵥ (M *ᵥ u)) := by
    intro u
    have hT : u ⬝ᵥ (Mᵀ *ᵥ u) = u ⬝ᵥ (M *ᵥ u) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    simp only [hA, AQ, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← hM, hT, ha, ad]
    ring
  have hApos : ∀ u : Fin (dn n) → ℝ, a * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u) := by
    intro u
    rw [hAform u]
    have := hCS u
    rw [abs_le] at this
    nlinarith
  -- symmetry of `A_Q`
  have hAsymm : ∀ x y : Fin (dn n) → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    have hAT : Aᵀ = A := by
      simp only [hA, AQ, transpose_add, transpose_smul, transpose_one, transpose_transpose]
      abel
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hAT, dotProduct_comm]
  -- invertibility of `A_Q`
  have hAinj : Function.Injective (A *ᵥ ·) := by
    intro x y hxy
    simp only at hxy
    have h0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h1 := hApos (x - y)
    rw [h0, dotProduct_zero] at h1
    have h2 : (x - y) ⬝ᵥ (x - y) = 0 := by
      have := hsq (x - y)
      nlinarith
    have h3 : x - y = 0 := by
      have := dotProduct_self_eq_zero.mp h2
      exact this
    exact sub_eq_zero.mp h3
  have hAunit : IsUnit A := mulVec_injective_iff_isUnit.mp hAinj
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  set w : Fin (dn n) → ℝ := A⁻¹ *ᵥ v with hw
  have hAw : A *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv A hAdet, one_mulVec]
  set m : ℝ := v ⬝ᵥ w with hm
  have hm' : m = w ⬝ᵥ (A *ᵥ w) := by rw [hm, hAw, dotProduct_comm]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at hAw
    rw [← hAw, dotProduct_zero] at hv
    exact zero_ne_one hv
  have hmpos : 0 < m := by
    have h1 := hApos w
    have h2 : 0 < w ⬝ᵥ w := by
      rcases (hsq w).lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hw0
    rw [hm']
    nlinarith
  have hsqm : 0 < √m := Real.sqrt_pos.mpr hmpos
  -- the quadratic form of `Abar` through the block of `A_Q`
  have keyA : ∀ Y : Fin n → ℝ,
      Y ⬝ᵥ (Abar Q *ᵥ Y) = (∑ i, Y i ^ 2) - (fun k => Y (Fin.castLE hdn k)) ⬝ᵥ
          (fun k => Y (Fin.castLE hdn k)) +
        (fun k => Y (Fin.castLE hdn k)) ⬝ᵥ (A *ᵥ (fun k => Y (Fin.castLE hdn k))) := by
    intro Y
    have := key Y
    simp only at this
    rw [this, hAform]
    ring
  -- the block part of the norm
  have hblock : ∀ Y : Fin n → ℝ, (fun k => Y (Fin.castLE hdn k)) ⬝ᵥ
      (fun k => Y (Fin.castLE hdn k)) ≤ ∑ i, Y i ^ 2 := by
    intro Y
    have : (fun k => Y (Fin.castLE hdn k)) ⬝ᵥ (fun k => Y (Fin.castLE hdn k)) =
        ∑ i, (if i.1 < (dn n) then Y i ^ 2 else 0) := by
      rw [sum_trunc hdn]
      · simp only [dotProduct]
        apply Finset.sum_congr rfl; intro k _
        simp [Fin.val_castLE, k.2]
        ring
      · intro i hi
        simp [show ¬ i.1 < (dn n) from by omega]
    rw [this]
    apply Finset.sum_le_sum; intro i _
    split_ifs
    · exact le_refl _
    · exact sq_nonneg _
  -- restriction of a padded vector
  have hpad_restr : ∀ x : Fin (dn n) → ℝ,
      (fun k => (padObj x).ofLp (Fin.castLE hdn k)) = x := by
    intro x
    funext k
    simp [padObj, Fin.val_castLE, k.2]
  have hpad_sq : ∀ x : Fin (dn n) → ℝ, ∑ i, (padObj x).ofLp i ^ 2 = x ⬝ᵥ x := by
    intro x
    rw [sum_trunc hdn]
    · simp only [dotProduct]
      apply Finset.sum_congr rfl; intro k _
      simp [padObj, Fin.val_castLE, k.2]
      ring
    · intro i hi
      simp [padObj, show ¬ i.1 < (dn n) from by omega]
  -- inner product with the padded objective
  have hinner : ∀ y : Ambient n,
      inner ℝ (padObj v) y = (fun k => y.ofLp (Fin.castLE hdn k)) ⬝ᵥ v := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [sum_trunc hdn]
    · apply Finset.sum_congr rfl; intro k _
      simp [padObj, Fin.val_castLE, k.2]
    · intro i hi
      simp [padObj, show ¬ i.1 < (dn n) from by omega]
  -- the support function
  have hsupp : supportFn (hardBody s Q) (padObj v) = s * √m := by
    unfold supportFn
    apply IsGreatest.csSup_eq
    constructor
    · -- attained at `y* = pad((s/√m) w)`
      refine ⟨padObj ((s / √m) • w), ?_, ?_⟩
      · show (padObj ((s / √m) • w)).ofLp ⬝ᵥ (Abar Q *ᵥ (padObj ((s / √m) • w)).ofLp) ≤ s ^ 2
        rw [keyA, hpad_restr, hpad_sq]
        rw [sub_self, zero_add, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← hm']
        have : (s / √m) * ((s / √m) * m) = s ^ 2 := by
          field_simp
          rw [Real.sq_sqrt hmpos.le]
        linarith
      · show inner ℝ (padObj v) (padObj ((s / √m) • w)) = s * √m
        rw [hinner, hpad_restr, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← hm]
        field_simp
        rw [Real.sq_sqrt hmpos.le]
    · rintro x ⟨y, hy, rfl⟩
      have hy' : y.ofLp ⬝ᵥ (Abar Q *ᵥ y.ofLp) ≤ s ^ 2 := hy
      show inner ℝ (padObj v) y ≤ s * √m
      rw [hinner]
      set u : Fin (dn n) → ℝ := fun k => y.ofLp (Fin.castLE hdn k) with hu
      have hkey := keyA y.ofLp
      have hbl := hblock y.ofLp
      rw [← hu] at hkey hbl
      have huA : u ⬝ᵥ (A *ᵥ u) ≤ s ^ 2 := by linarith
      have huv : u ⬝ᵥ v = w ⬝ᵥ (A *ᵥ u) := by
        rw [← hAw, hAsymm u w]
      rw [huv]
      -- positivity of the form at `w - t u`
      set t : ℝ := √m / s with ht
      have htpos : 0 < t := div_pos hsqm hs
      have hnn : 0 ≤ (w - t • u) ⬝ᵥ (A *ᵥ (w - t • u)) := by
        have := hApos (w - t • u)
        have := hsq (w - t • u)
        nlinarith
      have hexp : (w - t • u) ⬝ᵥ (A *ᵥ (w - t • u)) =
          w ⬝ᵥ (A *ᵥ w) - 2 * t * (w ⬝ᵥ (A *ᵥ u)) + t ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
        simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        rw [hAsymm u w]
        ring
      rw [hexp, ← hm'] at hnn
      have ht2 : t ^ 2 * s ^ 2 = m := by
        rw [ht, div_pow, Real.sq_sqrt hmpos.le]
        field_simp
      have huA0 : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
        have := hApos u
        have := hsq u
        nlinarith
      have h1 : t ^ 2 * (u ⬝ᵥ (A *ᵥ u)) ≤ m := by
        rw [← ht2]
        exact mul_le_mul_of_nonneg_left huA (sq_nonneg t)
      have h2 : 2 * t * (w ⬝ᵥ (A *ᵥ u)) ≤ 2 * m := by linarith
      have h3 : t * (w ⬝ᵥ (A *ᵥ u)) ≤ t * (s * √m) := by
        have : t * (s * √m) = m := by
          rw [ht]
          field_simp
          rw [Real.sq_sqrt hmpos.le]
        linarith
      exact le_of_mul_le_mul_left h3 htpos
  refine ⟨?_, ?_⟩
  · rw [hsupp]
  · rw [hsupp]
    unfold Zstat
    have hdpos : (0 : ℝ) ≤ (dn n : ℝ) := by positivity
    have had : 0 ≤ a * (dn n : ℝ) := mul_nonneg ha0.le hdpos
    rw [← ha, show (v ⬝ᵥ ((AQ Q)⁻¹ *ᵥ v)) = m from rfl]
    rw [Real.sqrt_mul had m]
    field_simp
