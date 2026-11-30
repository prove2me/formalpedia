-- Prove2me | solution 1 for RecGaussColoring.Main.T15.sdp_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:11:17.702664+00:00
-- url     : https://prove2.me/submissions/44a786a8-5bb6-4975-8d47-50fec7dc6886

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

-- ===== Base =====

open Matrix STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SDPSolver
-- ===== Sol_sdp_A.lean =====
namespace SDPProof

section S2

variable {K : Type} [Field K]

theorem quad_cons {m : ℕ} (B : Matrix (Fin (m+1)) (Fin (m+1)) K) (hB : B.IsSymm) (t : K) (x : Fin m → K) :
    (Fin.cons t x : Fin (m+1) → K) ⬝ᵥ B *ᵥ (Fin.cons t x) =
      B 0 0 * t * t + 2 * t * (∑ j, B 0 j.succ * x j) +
        x ⬝ᵥ (Matrix.of fun i j => B i.succ j.succ) *ᵥ x := by
  have hs : ∀ i j, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB i) j; simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
  have h1 : ∑ i : Fin m, x i * (B i.succ 0 * t + ∑ j : Fin m, B i.succ j.succ * x j) =
      t * ∑ j : Fin m, B 0 j.succ * x j + ∑ i : Fin m, x i * ∑ j : Fin m, B i.succ j.succ * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hs]; ring
  rw [h1]; ring

theorem quad_rank_one {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (b c : Fin m → K) (a : K) (x : Fin m → K) :
    x ⬝ᵥ (Matrix.of fun i j => A i j - c i * b j / a) *ᵥ x =
      x ⬝ᵥ A *ᵥ x - (∑ i, c i * x i) * (∑ j, b j * x j) / a := by
  have e : (∑ i, c i * x i) * (∑ j, b j * x j) / a = ∑ i, ∑ j, x i * (c i * b j / a * x j) := by
    rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
    Finset.mul_sum]

theorem isSymm_succ {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) K} (hA : A.IsSymm) :
    (Matrix.of fun i j : Fin m => A i.succ j.succ).IsSymm := by
  ext i j; simpa [Matrix.transpose_apply] using (congrFun (congrFun hA j.succ) i.succ).symm

theorem isSymm_schur {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) K} (hA : A.IsSymm) :
    (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).IsSymm := by
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hs i.succ j.succ, hs 0 i.succ, hs j.succ 0]; ring

theorem psdWitness_some : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), A.IsSymm →
    ∀ v, psdWitness m A = some v → v ⬝ᵥ A *ᵥ v < 0
  | 0, A, _, v, h => by simp [psdWitness] at h
  | m + 1, A, hA, v, h => by
    have hs : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
    unfold psdWitness at h
    by_cases h1 : A 0 0 < 0
    · rw [if_pos h1] at h
      cases h
      rw [quad_cons A hA]; simp; linarith
    rw [if_neg h1] at h
    by_cases h2 : A 0 0 = 0
    · rw [if_pos h2] at h
      split at h
      · rename_i j hj
        cases h
        have hb : A 0 j.succ ≠ 0 := by simpa using List.find?_some hj
        rw [quad_cons A hA]
        have e1 : (∑ x : Fin m, A 0 x.succ * (Pi.single j (1:ℚ) : Fin m → ℚ) x) = A 0 j.succ := by
          simp [Pi.single_apply]
        have e2 : (Pi.single j (1:ℚ) : Fin m → ℚ) ⬝ᵥ (Matrix.of fun i j => A i.succ j.succ) *ᵥ
            (Pi.single j (1:ℚ)) = A j.succ j.succ := by
          simp [dotProduct, mulVec, Pi.single_apply]
        rw [e1, e2, h2]
        have e3 : 2 * (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) * A 0 j.succ =
            -(A j.succ j.succ + 1) := by field_simp
        linarith
      · obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [quad_cons A hA]
        have := psdWitness_some m _ (isSymm_succ hA) v' hv'
        simp only [h2]; linarith
    · rw [if_neg h2] at h
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := psdWitness_some m _ (isSymm_schur hA) v' hv'
      have hq := quad_rank_one (Matrix.of fun i j => A i.succ j.succ) (fun j => A 0 j.succ)
        (fun i => A i.succ 0) (A 0 0) v'
      simp only [Matrix.of_apply] at hq
      rw [hq] at ih
      rw [quad_cons A hA]
      have hc : (∑ i, A i.succ 0 * v' i) = ∑ j, A 0 j.succ * v' j :=
        Finset.sum_congr rfl fun i _ => by rw [hs]
      rw [hc] at ih
      set β := ∑ j, A 0 j.succ * v' j
      have e : A 0 0 * (-β / A 0 0) * (-β / A 0 0) + 2 * (-β / A 0 0) * β = -(β * β / A 0 0) := by
        field_simp; ring
      linarith


theorem psdWitness_none : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), A.IsSymm →
    psdWitness m A = none → ∀ x : Fin m → ℝ, 0 ≤ x ⬝ᵥ (A.map (fun q : ℚ => (q : ℝ))) *ᵥ x
  | 0, A, _, h, x => by simp [dotProduct]
  | m + 1, A, hA, h, x => by
    have hs : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
    have hB : (A.map (fun q : ℚ => (q : ℝ))).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, hs]
    rw [← Fin.cons_self_tail x, quad_cons _ hB]
    set t := x 0
    set x' := Fin.tail x
    unfold psdWitness at h
    by_cases h1 : A 0 0 < 0
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : A 0 0 = 0
    · rw [if_pos h2] at h
      split at h
      · cases h
      · rename_i hn
        have hb : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hn j (List.mem_finRange j)
          simpa using this
        have ih := psdWitness_none m _ (isSymm_succ hA) (Option.map_eq_none_iff.mp h) x'
        have e : (Matrix.of fun i j : Fin m => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) =
            (Matrix.of fun i j : Fin m => A i.succ j.succ).map (fun q : ℚ => (q : ℝ)) := by
          ext i j; simp
        rw [e]
        simp [hb, h2]
        exact ih
    · rw [if_neg h2] at h
      have ha : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have ih := psdWitness_none m _ (isSymm_schur hA) (Option.map_eq_none_iff.mp h) x'
      have e : (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).map
            (fun q : ℚ => (q : ℝ)) =
          Matrix.of fun i j : Fin m => (Matrix.of fun i j : Fin m => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) i j
            - (fun i : Fin m => (A i.succ 0 : ℝ)) i * (fun j : Fin m => (A 0 j.succ : ℝ)) j /
              (A 0 0 : ℝ) := by
        ext i j; simp
      rw [e, quad_rank_one] at ih
      have hc : (∑ i, (A i.succ 0 : ℝ) * x' i) = ∑ j, (A 0 j.succ : ℝ) * x' j :=
        Finset.sum_congr rfl fun i _ => by rw [hs]
      simp only [Matrix.map_apply]
      rw [hc] at ih
      set β := ∑ j, (A 0 j.succ : ℝ) * x' j
      set q := x' ⬝ᵥ (Matrix.of fun i j => (A.map (fun q : ℚ => (q : ℝ))) i.succ j.succ) *ᵥ x'
      have har : (0 : ℝ) < A 0 0 := by exact_mod_cast ha
      have e2 : (A 0 0 : ℝ) * t * t + 2 * t * β = A 0 0 * (t + β / A 0 0) ^ 2 - β * β / A 0 0 := by
        field_simp; ring
      rw [e2]
      have : 0 ≤ (A 0 0 : ℝ) * (t + β / A 0 0) ^ 2 := by positivity
      have hq : x' ⬝ᵥ (Matrix.of fun i j : Fin m => (A i.succ j.succ : ℝ)) *ᵥ x' = q := rfl
      linarith


end S2

section S3

theorem sq_add_le_of_weights {u v X Y A B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 ≤ X * A) (hv : v ^ 2 ≤ Y * B) (hAB : A + B ≤ 1) : (u + v) ^ 2 ≤ X + Y := by
  have h1 : (2 * u * v) ^ 2 ≤ (X * B + Y * A) ^ 2 := by
    have : (u * v) ^ 2 ≤ (X * A) * (Y * B) := by
      rw [mul_pow]; exact mul_le_mul hu hv (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (X * B - Y * A)]
  have h2 : 2 * u * v ≤ X * B + Y * A := by
    have := abs_le_of_sq_le_sq' h1 (by positivity)
    exact this.2
  nlinarith [mul_nonneg hX hA, mul_nonneg hY hB]

/-- The whitened two-dimensional core of the central-cut containment. -/
theorem central_cut_scalar {P h m ρ d : ℝ} (hd : 2 ≤ d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hall : ∀ t : ℝ, (P + t * ρ) ^ 2 ≤ h + t ^ 2) :
    (P + m * (ρ - 1 / (d + 1))) ^ 2 ≤
      d ^ 2 / (d ^ 2 - 1) * (h + (1 - 2 / (d + 1)) * m ^ 2) := by
  have hh : P ^ 2 ≤ h := by simpa using hall 0
  -- discriminant
  have hdisc : discrim (1 - ρ ^ 2) (-(2 * P * ρ)) (h - P ^ 2) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have := hall t
    nlinarith
  unfold discrim at hdisc
  have hP : P ^ 2 ≤ h * (1 - ρ ^ 2) := by nlinarith
  have hD : 0 < d ^ 2 - 1 := by nlinarith
  have hd1 : 0 < d + 1 := by linarith
  -- weights
  set A := (ρ - 1 / (d + 1)) ^ 2 * ((d + 1) ^ 2 / d ^ 2) with hAdef
  set B := (1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2) with hBdef
  have hdpos : 0 < d := by linarith
  have hAB : A + B ≤ 1 := by
    rw [hAdef, hBdef]
    have key : ((d + 1) * ρ - 1) ^ 2 + (d ^ 2 - 1) * (1 - ρ ^ 2) ≤ d ^ 2 := by
      nlinarith [mul_nonneg hρ0 (sub_nonneg.mpr hρ1)]
    have e : (ρ - 1 / (d + 1)) ^ 2 * ((d + 1) ^ 2 / d ^ 2) + (1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2) =
        (((d + 1) * ρ - 1) ^ 2 + (d ^ 2 - 1) * (1 - ρ ^ 2)) / d ^ 2 := by
      field_simp
    rw [e, div_le_one (by positivity)]; exact key
  have hX : 0 ≤ d ^ 2 / (d + 1) ^ 2 * m ^ 2 := by positivity
  have hY : 0 ≤ d ^ 2 / (d ^ 2 - 1) * h := by
    have : 0 ≤ h := le_trans (sq_nonneg _) hh
    positivity
  have hu : (m * (ρ - 1 / (d + 1))) ^ 2 ≤ (d ^ 2 / (d + 1) ^ 2 * m ^ 2) * A := by
    rw [hAdef]; apply le_of_eq; field_simp
  have hv : P ^ 2 ≤ (d ^ 2 / (d ^ 2 - 1) * h) * B := by
    rw [hBdef]
    have e : d ^ 2 / (d ^ 2 - 1) * h * ((1 - ρ ^ 2) * ((d ^ 2 - 1) / d ^ 2)) = h * (1 - ρ ^ 2) := by
      field_simp
    rw [e]; exact hP
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by
    rw [hBdef]; exact mul_nonneg (by nlinarith) (div_nonneg hD.le (by positivity))
  have := sq_add_le_of_weights hY hX hB0 hA0 hv hu (by linarith)
  calc (P + m * (ρ - 1 / (d + 1))) ^ 2 ≤ d ^ 2 / (d ^ 2 - 1) * h + d ^ 2 / (d + 1) ^ 2 * m ^ 2 :=
        this
    _ = d ^ 2 / (d ^ 2 - 1) * (h + (1 - 2 / (d + 1)) * m ^ 2) := by
        field_simp; ring



variable {σ : Type} [Fintype σ]

/-- Dual-form ellipsoid membership: `y ∈ E(c, Q)`. -/
def InEll (c : σ → ℝ) (Q : Matrix σ σ ℝ) (y : σ → ℝ) : Prop :=
  ∀ x : σ → ℝ, (x ⬝ᵥ (y - c)) ^ 2 ≤ x ⬝ᵥ Q *ᵥ x

theorem dot_mulVec_comm {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (x a : σ → ℝ) :
    a ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]

theorem quad_add_smul {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (x a : σ → ℝ) (s : ℝ) :
    (x + s • a) ⬝ᵥ Q *ᵥ (x + s • a) =
      x ⬝ᵥ Q *ᵥ x + 2 * s * (x ⬝ᵥ Q *ᵥ a) + s ^ 2 * (a ⬝ᵥ Q *ᵥ a) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_comm hQ x a]; ring

theorem quad_rank_one_update (Q : Matrix σ σ ℝ) (u x : σ → ℝ) (κ ρ n : ℝ) :
    x ⬝ᵥ (Matrix.of fun i j => κ * (Q i j - ρ * (u i * u j) / n)) *ᵥ x =
      κ * (x ⬝ᵥ Q *ᵥ x - ρ * (x ⬝ᵥ u) ^ 2 / n) := by
  have e : (x ⬝ᵥ u) ^ 2 = ∑ i, ∑ j, x i * (u i * u j) * x j := by
    rw [sq, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Central-cut containment in dual form: `E(c,Q) ∩ {aᵀ(y-c) ≥ 0} ⊆ E(c', Q*)`. -/
theorem central_cut {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) {a c y : σ → ℝ} {d : ℝ} (hd : 2 ≤ d)
    (hn : 0 < a ⬝ᵥ Q *ᵥ a) (hy : InEll c Q y) (hcut : 0 ≤ a ⬝ᵥ (y - c)) :
    InEll (c + (1 / ((d + 1) * Real.sqrt (a ⬝ᵥ Q *ᵥ a))) • (Q *ᵥ a))
      (Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
        (Q i j - 2 / (d + 1) * ((Q *ᵥ a) i * (Q *ᵥ a) j) / (a ⬝ᵥ Q *ᵥ a))) y := by
  intro x
  set n := a ⬝ᵥ Q *ᵥ a with hn_def
  set sn := Real.sqrt n
  have hsn : 0 < sn := Real.sqrt_pos.mpr hn
  have hsn2 : sn ^ 2 = n := Real.sq_sqrt hn.le
  set g := x ⬝ᵥ Q *ᵥ x
  set m := x ⬝ᵥ Q *ᵥ a
  set p := x ⬝ᵥ (y - c)
  set r := a ⬝ᵥ (y - c)
  have hL : x ⬝ᵥ (y - (c + (1 / ((d + 1) * sn)) • (Q *ᵥ a))) = p - m / ((d + 1) * sn) := by
    rw [show y - (c + (1 / ((d + 1) * sn)) • (Q *ᵥ a)) = (y - c) - (1 / ((d + 1) * sn)) • (Q *ᵥ a)
      by abel, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [hL, quad_rank_one_update]
  have hall : ∀ s : ℝ, (p + s * r) ^ 2 ≤ g + 2 * s * m + s ^ 2 * n := by
    intro s
    have := hy (x + s • a)
    rw [quad_add_smul hQ, add_dotProduct, smul_dotProduct, smul_eq_mul] at this
    exact this
  have hr2 : r ^ 2 ≤ n := hy a
  set ρ := r / sn
  set m' := m / sn
  have hρ0 : 0 ≤ ρ := div_nonneg hcut hsn.le
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one hsn]
    have : r ≤ |r| := le_abs_self r
    have : |r| ≤ sn := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hr2
    linarith
  have hall' : ∀ t : ℝ, ((p - m' * ρ) + t * ρ) ^ 2 ≤ (g - m' ^ 2) + t ^ 2 := by
    intro t
    have := hall (t / sn - m / n)
    have e1 : p + (t / sn - m / n) * r = (p - m' * ρ) + t * ρ := by
      simp only [ρ, m']; rw [← hsn2]; field_simp; ring
    have e2 : g + 2 * (t / sn - m / n) * m + (t / sn - m / n) ^ 2 * n = (g - m' ^ 2) + t ^ 2 := by
      simp only [m']; rw [← hsn2]; field_simp; ring
    rw [e1, e2] at this; exact this
  have key := central_cut_scalar (m := m') hd hρ0 hρ1 hall'
  have hxu : x ⬝ᵥ (Q *ᵥ a) = m := rfl
  rw [hxu]
  have e3 : p - m / ((d + 1) * sn) = (p - m' * ρ) + m' * (ρ - 1 / (d + 1)) := by
    simp only [m']; field_simp; ring
  have e4 : g - 2 / (d + 1) * m ^ 2 / n = (g - m' ^ 2) + (1 - 2 / (d + 1)) * m' ^ 2 := by
    simp only [m']; rw [← hsn2]; field_simp; ring
  rw [e3, e4]; exact key


end S3

section S4

variable {K : Type} [Field K]

theorem det_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin m =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  set c : Fin (m+1) → K := Fin.cons 0 (fun i => A i.succ 0 / A 0 0) with hc
  set B : Matrix (Fin (m+1)) (Fin (m+1)) K := Matrix.of fun i j => A i j - c i * A 0 j with hB
  have hB0 : ∀ j, B 0 j = A 0 j := by intro j; simp [hB, hc]
  have h1 : A.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc])
    intro i j; rw [hB0]; simp [hB]
  rw [h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := by
    intro i; simp only [hB, hc, Matrix.of_apply, Fin.cons_succ]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, hB0]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, hB, hc, Matrix.of_apply, Fin.cons_succ]
  ring


/-- Schur form of a symmetric quadratic form: with `t = -α/a` the value is the Schur form. -/
theorem quad_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : A.IsSymm) (ha : A 0 0 ≠ 0)
    (t : ℝ) (x : Fin m → ℝ) :
    (Fin.cons t x : Fin (m+1) → ℝ) ⬝ᵥ A *ᵥ (Fin.cons t x) =
      A 0 0 * (t + (∑ j, A 0 j.succ * x j) / A 0 0) ^ 2 +
        x ⬝ᵥ (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) *ᵥ x := by
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
  have hq := quad_rank_one (Matrix.of fun i j : Fin m => A i.succ j.succ) (fun j => A 0 j.succ)
    (fun i => A i.succ 0) (A 0 0) x
  simp only [Matrix.of_apply] at hq
  rw [hq, quad_cons A hA]
  have hc : (∑ i, A i.succ 0 * x i) = ∑ j, A 0 j.succ * x j :=
    Finset.sum_congr rfl fun i _ => by rw [hs]
  rw [hc]
  field_simp
  ring

theorem det_mono_fin : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ), A.IsSymm → B.IsSymm →
    (∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) → (∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) →
    0 < A.det ∧ A.det ≤ B.det
  | 0, A, B, _, _, _, _ => by simp
  | m + 1, A, B, hA, hB, hpos, hle => by
    have ha : 0 < A 0 0 := by
      have := hpos (Fin.cons 1 0) (by intro h; have := congrFun h 0; simp at this)
      rw [quad_cons A hA] at this; simpa using this
    have hb : A 0 0 ≤ B 0 0 := by
      have := hle (Fin.cons 1 0)
      rw [quad_cons A hA, quad_cons B hB] at this; simpa using this
    have hb0 : 0 < B 0 0 := lt_of_lt_of_le ha hb
    set SA := Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
    set SB := Matrix.of fun i j : Fin m => B i.succ j.succ - B i.succ 0 * B 0 j.succ / B 0 0
    have hSApos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ SA *ᵥ x := by
      intro x hx
      have hne : (Fin.cons (-(∑ j, A 0 j.succ * x j) / A 0 0) x : Fin (m+1) → ℝ) ≠ 0 := by
        intro h; apply hx; funext i; have := congrFun h i.succ; simpa using this
      have := hpos _ hne
      rw [quad_schur A hA ha.ne'] at this
      have e : -(∑ j, A 0 j.succ * x j) / A 0 0 + (∑ j, A 0 j.succ * x j) / A 0 0 = 0 := by ring
      rw [e] at this; simpa using this
    have hSle : ∀ x, x ⬝ᵥ SA *ᵥ x ≤ x ⬝ᵥ SB *ᵥ x := by
      intro x
      set t := -(∑ j, B 0 j.succ * x j) / B 0 0
      have h1 := hle (Fin.cons t x)
      rw [quad_schur A hA ha.ne', quad_schur B hB hb0.ne'] at h1
      have e : t + (∑ j, B 0 j.succ * x j) / B 0 0 = 0 := by simp only [t]; ring
      rw [e] at h1
      have : 0 ≤ A 0 0 * (t + (∑ j, A 0 j.succ * x j) / A 0 0) ^ 2 := by positivity
      simp at h1; linarith
    obtain ⟨ih1, ih2⟩ := det_mono_fin m SA SB (isSymm_schur hA) (isSymm_schur hB) hSApos hSle
    rw [det_schur A ha.ne', det_schur B hb0.ne']
    exact ⟨mul_pos ha ih1, mul_le_mul hb ih2 ih1.le hb0.le⟩


variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem quad_reindex (e : σ ≃ Fin (Fintype.card σ)) (A : Matrix σ σ ℝ) (x : Fin (Fintype.card σ) → ℝ) :
    x ⬝ᵥ (reindex e e A) *ᵥ x = (x ∘ e) ⬝ᵥ A *ᵥ (x ∘ e) := by
  simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Function.comp]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

/-- Determinant monotonicity in the Loewner order (for a positive definite smaller matrix). -/
theorem det_mono (A B : Matrix σ σ ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (hle : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) :
    0 < A.det ∧ A.det ≤ B.det := by
  set e := Fintype.equivFin σ
  rw [← det_reindex_self e A, ← det_reindex_self e B]
  apply det_mono_fin
  · show (reindex e e A)ᵀ = reindex e e A
    rw [transpose_reindex, hA]
  · show (reindex e e B)ᵀ = reindex e e B
    rw [transpose_reindex, hB]
  · intro x hx
    rw [quad_reindex]
    apply hpos
    intro h; apply hx; funext i
    have := congrFun h (e.symm i); simpa using this
  · intro x; rw [quad_reindex, quad_reindex]; exact hle _

/-- `Q ⪰ ρ I` with `ρ > 0` gives `det Q ≥ ρ^d`. -/
theorem det_ge_of_ge_smul_one (Q : Matrix σ σ ℝ) (hQ : Qᵀ = Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ∀ x, ρ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x) : ρ ^ Fintype.card σ ≤ Q.det := by
  have h := det_mono (ρ • (1 : Matrix σ σ ℝ)) Q (by simp) hQ ?_ ?_
  · simpa [det_smul] using h.2
  · intro x hx
    have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have : 0 < x ⬝ᵥ x := lt_of_le_of_ne h0 (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
    simpa [smul_mulVec, one_mulVec] using mul_pos hρ this
  · intro x; simpa [smul_mulVec, one_mulVec] using hle x


theorem det_rank_one (Q : Matrix σ σ ℝ) (a : σ → ℝ) (κ ρ : ℝ) (hn : a ⬝ᵥ Q *ᵥ a ≠ 0) :
    (Matrix.of fun i j => κ * (Q i j - ρ * ((Q *ᵥ a) i * (Q *ᵥ a) j) / (a ⬝ᵥ Q *ᵥ a))).det =
      κ ^ Fintype.card σ * ((1 - ρ) * Q.det) := by
  set n := a ⬝ᵥ Q *ᵥ a
  set w : σ → ℝ := (-(ρ / n)) • a
  have hM : (Matrix.of fun i j => κ * (Q i j - ρ * ((Q *ᵥ a) i * (Q *ᵥ a) j) / n)) =
      κ • (Q * (1 + replicateCol Unit w * replicateRow Unit (Q *ᵥ a))) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, w, Pi.smul_apply, smul_eq_mul]
    have : ∑ x, Q i x * (-(ρ / n) * a x) = -(ρ / n) * (Q *ᵥ a) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this]; ring
  rw [hM, det_smul, det_mul, det_one_add_replicateCol_mul_replicateRow]
  have : (Q *ᵥ a) ⬝ᵥ w = -(ρ / n) * n := by
    simp only [w, dotProduct_smul, smul_eq_mul, n, dotProduct_comm]
  rw [this]; field_simp; ring


end S4

section S5

theorem pow_le_inv_of_bernoulli {y : ℝ} (N : ℕ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hNy : (N : ℝ) * y < 1) :
    (1 + y) ^ N ≤ 1 / (1 - N * y) := by
  have h1 : 1 + N * (-y) ≤ (1 + -y) ^ N := one_add_mul_le_pow (by linarith) N
  have h2 : (1 + y) ^ N * (1 - y) ^ N ≤ 1 := by
    rw [← mul_pow]
    have : (1 + y) * (1 - y) = 1 - y ^ 2 := by ring
    rw [this]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos : 0 < 1 - N * y := by linarith
  rw [le_div_iff₀ hpos]
  have h3 : 1 - N * y ≤ (1 - y) ^ N := by simpa [sub_eq_add_neg] using h1
  have h4 : 0 ≤ (1 + y) ^ N := pow_nonneg (by linarith) N
  nlinarith

/-- One-step determinant factor of the rounded central cut. -/
theorem step_factor (N : ℕ) (hN : 2 ≤ N) :
    (1 + 3 * (1 / (12 * (N : ℝ) ^ 2))) ^ N * (((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) ^ N *
      (1 - 2 / ((N : ℝ) + 1))) ≤ (2 * N + 1) / (2 * N + 2) := by
  set d : ℝ := (N : ℝ) with hd
  have hd2 : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast hN
  have hdpos : 0 < d := by linarith
  -- (d²/(d²-1))^N ≤ d/(d-1)
  have hA : (d ^ 2 / (d ^ 2 - 1)) ^ N ≤ d / (d - 1) := by
    have hb : 1 + N * (-(1 / d ^ 2)) ≤ (1 + -(1 / d ^ 2)) ^ N :=
      one_add_mul_le_pow (by
        have : 1 / d ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith) N
    rw [← hd] at hb
    have e1 : 1 + d * (-(1 / d ^ 2)) = (d - 1) / d := by field_simp; ring
    have e2 : 1 + -(1 / d ^ 2) = (d ^ 2 - 1) / d ^ 2 := by field_simp; ring
    rw [e1, e2] at hb
    have hpos : 0 < (d - 1) / d := by apply div_pos <;> linarith
    have : (d ^ 2 / (d ^ 2 - 1)) ^ N = 1 / ((d ^ 2 - 1) / d ^ 2) ^ N := by
      rw [one_div, ← inv_pow, inv_div]
    have hq : 0 < (d ^ 2 - 1) / d ^ 2 := div_pos (by nlinarith) (by positivity)
    rw [this, div_le_div_iff₀ (pow_pos hq N) (by linarith)]
    have : d / (d - 1) = 1 / ((d - 1) / d) := by field_simp
    calc 1 * (d - 1) ≤ d * ((d ^ 2 - 1) / d ^ 2) ^ N := by
          have := mul_le_mul_of_nonneg_left hb hdpos.le
          rw [mul_div_cancel₀ _ hdpos.ne'] at this; linarith
      _ = _ := by ring
  -- (1 + 1/(4d²))^N ≤ 4d/(4d-1)
  have hB : (1 + 3 * (1 / (12 * d ^ 2))) ^ N ≤ 4 * d / (4 * d - 1) := by
    have e : 3 * (1 / (12 * d ^ 2)) = 1 / (4 * d ^ 2) := by field_simp; ring
    rw [e]
    have h := pow_le_inv_of_bernoulli (y := 1 / (4 * d ^ 2)) N (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by
      rw [← hd]; rw [show d * (1 / (4 * d ^ 2)) = 1 / (4 * d) by field_simp]
      rw [div_lt_one (by positivity)]; linarith)
    rw [← hd] at h
    have e2 : 1 / (1 - d * (1 / (4 * d ^ 2))) = 4 * d / (4 * d - 1) := by
      field_simp
    rw [e2] at h; exact h
  have hC : (0 : ℝ) ≤ 1 - 2 / (d + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h0A : 0 ≤ (d ^ 2 / (d ^ 2 - 1)) ^ N := by
    apply pow_nonneg; apply div_nonneg (by positivity); nlinarith
  calc (1 + 3 * (1 / (12 * d ^ 2))) ^ N * ((d ^ 2 / (d ^ 2 - 1)) ^ N * (1 - 2 / (d + 1)))
      ≤ 4 * d / (4 * d - 1) * (d / (d - 1) * (1 - 2 / (d + 1))) := by
        apply mul_le_mul hB (mul_le_mul_of_nonneg_right hA hC) (mul_nonneg h0A hC)
        apply div_nonneg <;> linarith
    _ ≤ (2 * d + 1) / (2 * d + 2) := by
        have h1 : 0 < d - 1 := by linarith
        have h2 : 0 < 4 * d - 1 := by linarith
        have h3 : 0 < d + 1 := by linarith
        have e : 4 * d / (4 * d - 1) * (d / (d - 1) * (1 - 2 / (d + 1))) =
            4 * d ^ 2 / ((4 * d - 1) * (d + 1)) := by
          field_simp; ring
        rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith

theorem gamma_pow_le_half (N : ℕ) :
    (((2 * N + 1 : ℝ)) / (2 * N + 2)) ^ (2 * N + 2) ≤ 1 / 2 := by
  have hb := one_add_mul_le_pow (a := 1 / (2 * (N : ℝ) + 1)) (by
    have : 0 ≤ 1 / (2 * (N : ℝ) + 1) := by positivity
    linarith) (2 * N + 2)
  have e : (1 : ℝ) + 1 / (2 * N + 1) = (2 * N + 2) / (2 * N + 1) := by field_simp; ring
  rw [e] at hb
  have h2 : (2 : ℝ) ≤ ((2 * N + 2) / (2 * N + 1)) ^ (2 * N + 2) := by
    have : (1 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) * (1 / (2 * N + 1)) := by
      push_cast; rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  have e2 : ((2 * N + 1 : ℝ) / (2 * N + 2)) ^ (2 * N + 2) =
      1 / ((2 * N + 2) / (2 * N + 1)) ^ (2 * N + 2) := by
    rw [one_div, ← inv_pow, inv_div]
  rw [e2, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith


end S5

section S7

theorem dyRound_le (p : ℕ) (x : ℚ) : dyRound p x ≤ x := by
  unfold dyRound
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_dyRound (p : ℕ) (x : ℚ) : x - 1 / 2 ^ p < dyRound p x := by
  unfold dyRound
  rw [lt_div_iff₀ (by positivity)]
  have := Int.lt_floor_add_one (x * 2 ^ p)
  have e : (x - 1 / 2 ^ p) * 2 ^ p = x * 2 ^ p - 1 := by field_simp
  rw [e]; linarith

theorem abs_dyRound_sub (p : ℕ) (x : ℚ) : |((dyRound p x : ℚ) : ℝ) - (x : ℝ)| ≤ 1 / 2 ^ p := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  rw [abs_le]
  constructor
  · have : ((x - 1 / 2 ^ p : ℚ) : ℝ) ≤ (dyRound p x : ℝ) := by exact_mod_cast h2.le
    push_cast at this; linarith
  · have : ((dyRound p x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) ≤ 1 / 2 ^ p := by positivity
    linarith

theorem sqrtLow_spec (p : ℕ) {x : ℚ} (hx : 0 < x) :
    0 < sqrtLow p x ∧ sqrtLow p x ^ 2 ≤ x ∧ x ≤ (sqrtLow p x * (1 + 1 / 2 ^ p)) ^ 2 := by
  unfold sqrtLow
  set N := x.num.toNat * x.den * 4 ^ p with hN
  set r := Nat.sqrt N
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hnumN : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have hnum1 : 1 ≤ x.num.toNat := by omega
  have hden : 1 ≤ x.den := x.den_pos
  have hN4 : 4 ^ p ≤ N := by
    rw [hN]
    calc 4 ^ p = 1 * 1 * 4 ^ p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum1 hden)
  have hr : 2 ^ p ≤ r := by
    rw [Nat.le_sqrt]
    calc 2 ^ p * 2 ^ p = 4 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ N := hN4
  have hr2 : r * r ≤ N := Nat.sqrt_le N
  have hr3 : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
  have hxq : x = (x.num.toNat : ℚ) / x.den := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast hnumN]
    exact (Rat.num_div_den x).symm
  -- cast facts
  have hrQ : (2 : ℚ) ^ p ≤ r := by exact_mod_cast hr
  have hr2Q : (r : ℚ) * r ≤ (x.num.toNat : ℚ) * x.den * 4 ^ p := by exact_mod_cast hr2
  have hr3Q : (x.num.toNat : ℚ) * x.den * 4 ^ p < ((r : ℚ) + 1) * ((r : ℚ) + 1) := by
    exact_mod_cast hr3
  have hd0 : (0 : ℚ) < x.den := by exact_mod_cast hden
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have h4p : (4 : ℚ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  rw [h4p] at hr2Q hr3Q
  set Dd : ℚ := (x.den : ℚ) with hDd
  set A : ℚ := (x.num.toNat : ℚ) with hA
  clear_value Dd A
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hxq, div_pow, div_le_div_iff₀ (by positivity) hd0]
    have e : A * (2 ^ p * Dd) ^ 2 =
        ((A : ℚ) * Dd * (2 ^ p * 2 ^ p)) * Dd := by ring
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right hr2Q hd0.le
  · rw [hxq, div_le_iff₀ hd0]
    have e : ((r : ℚ) / (2 ^ p * Dd) * (1 + 1 / 2 ^ p)) ^ 2 * Dd =
        ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 / (2 ^ p * 2 ^ p * Dd) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (r : ℚ) + 1 ≤ r * (1 + 1 / 2 ^ p) := by
      have : (1 : ℚ) ≤ r * (1 / 2 ^ p) := by rw [mul_one_div, le_div_iff₀ h2p]; linarith
      linarith
    have h2 : ((r : ℚ) + 1) * ((r : ℚ) + 1) ≤ ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h1 (by positivity) (by positivity)
    have h3 : A * Dd * (2 ^ p * 2 ^ p) * Dd ≤
        ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd := mul_le_mul_of_nonneg_right hr3Q.le hd0.le
    calc A * (2 ^ p * 2 ^ p * Dd)
        = A * Dd * (2 ^ p * 2 ^ p) * Dd / Dd := by field_simp
      _ ≤ ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd / Dd := by
          exact div_le_div_of_nonneg_right h3 hd0.le
      _ = ((r : ℚ) + 1) * ((r : ℚ) + 1) := by field_simp
      _ ≤ _ := h2


end S7

end SDPProof

-- ===== Sol_sdp_C.lean =====
namespace SDPProof
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def castV (v : σ → ℚ) : σ → ℝ := fun i => (v i : ℝ)
def castM (Q : Matrix σ σ ℚ) : Matrix σ σ ℝ := Q.map (fun q => (q : ℝ))

omit [DecidableEq σ] in
lemma castM_mulVec (Q : Matrix σ σ ℚ) (a : σ → ℚ) : castM Q *ᵥ castV a = castV (Q *ᵥ a) := by
  ext i; simp [castM, castV, mulVec, dotProduct]

omit [DecidableEq σ] in
lemma castV_dot (a b : σ → ℚ) : castV a ⬝ᵥ castV b = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [castV, dotProduct]

omit [DecidableEq σ] in
lemma cs_psd {Q : Matrix σ σ ℝ} (hQ : Qᵀ = Q) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ Q *ᵥ x) (x a : σ → ℝ) :
    (x ⬝ᵥ Q *ᵥ a) ^ 2 ≤ (x ⬝ᵥ Q *ᵥ x) * (a ⬝ᵥ Q *ᵥ a) := by
  have h := discrim_le_zero (a := a ⬝ᵥ Q *ᵥ a) (b := 2 * (x ⬝ᵥ Q *ᵥ a)) (c := x ⬝ᵥ Q *ᵥ x) (by
    intro s
    have := hpsd (x + s • a)
    rw [quad_add_smul hQ] at this
    linarith)
  unfold discrim at h
  nlinarith

omit [DecidableEq σ] in
lemma l1_sq_le (x : σ → ℝ) : (∑ i, |x i|) ^ 2 ≤ Fintype.card σ * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have e : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [e]; exact h

omit [DecidableEq σ] in
lemma dot_sq_le_of_abs (x δ : σ → ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i, |δ i| ≤ e) :
    (x ⬝ᵥ δ) ^ 2 ≤ e ^ 2 * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have h1 : |x ⬝ᵥ δ| ≤ e * ∑ i, |x i| := by
    unfold dotProduct
    calc |∑ i, x i * δ i| ≤ ∑ i, |x i * δ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| * e := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
      _ = e * ∑ i, |x i| := by rw [← Finset.sum_mul, mul_comm]
  have h2 : (x ⬝ᵥ δ) ^ 2 ≤ (e * ∑ i, |x i|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (x ⬝ᵥ δ) ^ 2 ≤ (e * ∑ i, |x i|) ^ 2 := h2
    _ = e ^ 2 * (∑ i, |x i|) ^ 2 := by ring
    _ ≤ e ^ 2 * (Fintype.card σ * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (l1_sq_le x) (by positivity)

omit [DecidableEq σ] in
lemma quad_err (x : σ → ℝ) (R : Matrix σ σ ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |R i j| ≤ e) :
    |x ⬝ᵥ R *ᵥ x| ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have e1 : x ⬝ᵥ R *ᵥ x = ∑ i, ∑ j, x i * R i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have e2 : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by rw [sq, Finset.sum_mul_sum]
  have h1 : |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have := h i j
    have h0 : 0 ≤ |x i| * |x j| := by positivity
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  calc |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := h1
    _ ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (l1_sq_le x) he

lemma sq_add_le_of_sq {u v e1 e2 q : ℝ} (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hq : 0 ≤ q)
    (hu : u ^ 2 ≤ e1 ^ 2 * q) (hv : v ^ 2 ≤ e2 ^ 2 * q) : (u + v) ^ 2 ≤ (e1 + e2) ^ 2 * q := by
  have h1 : (u * v) ^ 2 ≤ (e1 * e2 * q) ^ 2 := by
    rw [mul_pow]
    calc u ^ 2 * v ^ 2 ≤ (e1 ^ 2 * q) * (e2 ^ 2 * q) :=
          mul_le_mul hu hv (sq_nonneg _) (by positivity)
      _ = (e1 * e2 * q) ^ 2 := by ring
  have h2 : u * v ≤ e1 * e2 * q := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  nlinarith

omit [DecidableEq σ] in
lemma ell_shift {c δ y : σ → ℝ} {Q : Matrix σ σ ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hy : InEll c Q y)
    (hδ : ∀ x, (x ⬝ᵥ δ) ^ 2 ≤ ε ^ 2 * (x ⬝ᵥ Q *ᵥ x)) :
    ∀ x, (x ⬝ᵥ (y - (c + δ))) ^ 2 ≤ (1 + ε) ^ 2 * (x ⬝ᵥ Q *ᵥ x) := by
  intro x
  have h1 := hy x
  have hq : 0 ≤ x ⬝ᵥ Q *ᵥ x := le_trans (sq_nonneg _) h1
  have e : x ⬝ᵥ (y - (c + δ)) = x ⬝ᵥ (y - c) + (-(x ⬝ᵥ δ)) := by
    rw [show y - (c + δ) = (y - c) - δ by abel, dotProduct_sub]; ring
  rw [e]
  exact sq_add_le_of_sq zero_le_one hε hq (by simpa using h1) (by simpa using hδ x)


lemma cutUpdate_eq (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : 0 < a ⬝ᵥ Q *ᵥ a) :
    cutUpdate p c Q a =
      (fun i => dyRound p (c i + (Q *ᵥ a) i /
          (((Fintype.card σ : ℚ) + 1) * sqrtLow p (a ⬝ᵥ Q *ᵥ a))),
        Matrix.of fun i j => dyRound p ((1 + 2 * slack (Fintype.card σ)) * qStar Q a i j)) := by
  simp only [cutUpdate]
  rw [if_neg (not_le.mpr hn)]

omit [DecidableEq σ] in
lemma castM_qStar (Q : Matrix σ σ ℚ) (a : σ → ℚ) :
    castM (qStar Q a) = Matrix.of fun i j => (Fintype.card σ : ℝ) ^ 2 / ((Fintype.card σ : ℝ) ^ 2 - 1) *
      (castM Q i j - 2 / ((Fintype.card σ : ℝ) + 1) * ((castM Q *ᵥ castV a) i * (castM Q *ᵥ castV a) j) /
        (castV a ⬝ᵥ castM Q *ᵥ castV a)) := by
  ext i j
  simp only [castM_mulVec, castV_dot]
  simp [castM, qStar, castV]

omit [DecidableEq σ] in
lemma qStar_symm {Q : Matrix σ σ ℚ} (hQ : Qᵀ = Q) (a : σ → ℚ) (i j : σ) :
    qStar Q a j i = qStar Q a i j := by
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ i) j; simpa [Matrix.transpose_apply] using this
  simp only [qStar, Matrix.of_apply, this, mul_comm ((Q *ᵥ a) j)]


lemma eps_bound {e β : ℝ} (h0 : 0 ≤ e) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (he : e ≤ β / 6) :
    (1 + (e + β / 6)) ^ 2 ≤ 1 + β := by
  have hε1 : e + β / 6 ≤ β / 3 := by linarith
  have hε0 : 0 ≤ e + β / 6 := by positivity
  have hε2 : (e + β / 6) ^ 2 ≤ (e + β / 6) * (1 / 3) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hε0
  nlinarith

/-- One rounded central-cut step: symmetry, a lower eigenvalue bound, determinant decay, and
containment of the cut half-ellipsoid. -/
theorem cut_step (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hQℓ : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x) (ha : a ≠ 0)
    (hA : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ≤ (slack (Fintype.card σ) : ℝ) * (ℓ / 4))
    (hB : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ^ 2 ≤ ((slack (Fintype.card σ) : ℝ) / 6) ^ 2 * (ℓ / 4))
    (hC : (1 : ℝ) / 2 ^ p ≤ (slack (Fintype.card σ) : ℝ) / 6) :
    (cutUpdate p c Q a).2ᵀ = (cutUpdate p c Q a).2 ∧
    (∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (cutUpdate p c Q a).2 *ᵥ x) ∧
    (castM (cutUpdate p c Q a).2).det ≤
      (2 * (Fintype.card σ : ℝ) + 1) / (2 * (Fintype.card σ : ℝ) + 2) * (castM Q).det ∧
    ∀ y, InEll (castV c) (castM Q) y → 0 ≤ castV a ⬝ᵥ (y - castV c) →
      InEll (castV (cutUpdate p c Q a).1) (castM (cutUpdate p c Q a).2) y := by
  set N := Fintype.card σ with hN
  set d : ℝ := (N : ℝ) with hd_def
  have hd2 : (2 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  set β : ℝ := (slack N : ℝ) with hβ
  have hβv : β = 1 / (12 * d ^ 2) := by rw [hβ]; simp [slack, hd_def]
  have hβ0 : 0 < β := by rw [hβv]; positivity
  have hβ1 : β ≤ 1 := by rw [hβv, div_le_one (by positivity)]; nlinarith
  set Qr := castM Q with hQr
  set ar := castV a with har
  have hQrs : Qrᵀ = Qr := by
    rw [hQr]; ext i j; simp [castM, Matrix.transpose_apply]
    have := congrFun (congrFun hQs i) j; simpa [Matrix.transpose_apply] using this
  have hQpsd : ∀ x, 0 ≤ x ⬝ᵥ Qr *ᵥ x := fun x =>
    le_trans (mul_nonneg hℓ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hQℓ x)
  -- n > 0
  have har0 : ar ≠ 0 := by
    intro h; apply ha; funext i; have := congrFun h i; simpa [har, castV] using this
  have haa : 0 < ar ⬝ᵥ ar := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (ar i))
    (fun h => har0 (dotProduct_self_eq_zero.mp h.symm))
  set nr := ar ⬝ᵥ Qr *ᵥ ar with hnr
  have hnr0 : 0 < nr := lt_of_lt_of_le (mul_pos hℓ haa) (hQℓ ar)
  have hnq : nr = ((a ⬝ᵥ Q *ᵥ a : ℚ) : ℝ) := by rw [hnr, hQr, har, castM_mulVec, castV_dot]
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := by exact_mod_cast (hnq ▸ hnr0)
  rw [cutUpdate_eq p c Q a hn]
  simp only
  -- Q* facts
  set ur := Qr *ᵥ ar with hur
  set Qs := castM (qStar Q a) with hQs_def
  have hQs_eq : Qs = Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
      (Qr i j - 2 / (d + 1) * (ur i * ur j) / nr) := castM_qStar Q a
  have hqs : ∀ x, x ⬝ᵥ Qs *ᵥ x = d ^ 2 / (d ^ 2 - 1) * (x ⬝ᵥ Qr *ᵥ x - 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr) := by
    intro x; rw [hQs_eq]
    have := quad_rank_one_update Qr ur x (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) nr
    simpa [mul_div_assoc] using this
  have hcs : ∀ x, (x ⬝ᵥ ur) ^ 2 ≤ (x ⬝ᵥ Qr *ᵥ x) * nr := fun x => cs_psd hQrs hQpsd x ar
  have hD1 : 0 < d ^ 2 - 1 := by nlinarith
  have hqs_lo : ∀ x, (d / (d + 1)) ^ 2 * (x ⬝ᵥ Qr *ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    rw [hqs]
    have h1 : (x ⬝ᵥ ur) ^ 2 / nr ≤ x ⬝ᵥ Qr *ᵥ x := by rw [div_le_iff₀ hnr0]; exact hcs x
    have e : (d / (d + 1)) ^ 2 = d ^ 2 / (d ^ 2 - 1) * (1 - 2 / (d + 1)) := by
      field_simp; ring
    rw [e]
    have h2 : 0 ≤ d ^ 2 / (d ^ 2 - 1) := by positivity
    have h3 : 0 ≤ 2 / (d + 1) := by positivity
    have : 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr ≤ 2 / (d + 1) * (x ⬝ᵥ Qr *ᵥ x) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  have hquarter : (1 : ℝ) / 4 ≤ (d / (d + 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  have hqs_ℓ : ∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    have h1 := hqs_lo x
    have h2 := hQℓ x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h3 : 0 ≤ x ⬝ᵥ Qr *ᵥ x := hQpsd x
    nlinarith
  have hg4 : ∀ x, x ⬝ᵥ Qr *ᵥ x ≤ 4 * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x; have := hqs_lo x; have := hQpsd x; nlinarith
  -- rounded shape matrix
  set Q2 : Matrix σ σ ℚ := Matrix.of fun i j => dyRound p ((1 + 2 * slack N) * qStar Q a i j) with hQ2
  set R : Matrix σ σ ℝ := castM Q2 - (1 + 2 * β) • Qs with hR
  have hRb : ∀ i j, |R i j| ≤ 1 / 2 ^ p := by
    intro i j
    have := abs_dyRound_sub p ((1 + 2 * slack N) * qStar Q a i j)
    simpa [hR, castM, hQ2, hQs_def, hβ] using this
  have hRq : ∀ x, |x ⬝ᵥ R *ᵥ x| ≤ β * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x
    have h1 : |x ⬝ᵥ R *ᵥ x| ≤ 1 / 2 ^ p * (d * (x ⬝ᵥ x)) := quad_err x R (by positivity) hRb
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h2 : 1 / 2 ^ p * (d * (x ⬝ᵥ x)) ≤ β * (ℓ / 4) * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_right hA hxx
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) hβ0.le
    nlinarith
  have hQ2q : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x = (1 + 2 * β) * (x ⬝ᵥ Qs *ᵥ x) + x ⬝ᵥ R *ᵥ x := by
    intro x
    have : castM Q2 = (1 + 2 * β) • Qs + R := by rw [hR]; abel
    rw [this, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ2lo : ∀ x, (1 + β) * (x ⬝ᵥ Qs *ᵥ x) ≤ x ⬝ᵥ castM Q2 *ᵥ x := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).1; linarith
  have hQ2hi : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x ≤ (1 + 3 * β) * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).2; linarith
  have hQs_nonneg : ∀ x, 0 ≤ x ⬝ᵥ Qs *ᵥ x := fun x =>
    le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hqs_ℓ x)
  have hQ2s : Q2ᵀ = Q2 := by
    ext i j
    simp only [hQ2, Matrix.transpose_apply, Matrix.of_apply, qStar_symm hQs]
  refine ⟨hQ2s, ?_, ?_, ?_⟩
  · intro x
    have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
    nlinarith
  · -- determinant
    have hQ2rs : (castM Q2)ᵀ = castM Q2 := by
      ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
      rw [← Matrix.transpose_apply Q2 i j, hQ2s]
    have hQss : Qsᵀ = Qs := by
      rw [hQs_def]; ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
      rw [qStar_symm hQs]
    have hmono := det_mono (castM Q2) ((1 + 3 * β) • Qs) hQ2rs (by rw [transpose_smul, hQss])
      (fun x hx => by
        have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
          (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
        have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
        have : 0 < ℓ / 4 * (x ⬝ᵥ x) := by positivity
        nlinarith)
      (fun x => by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact hQ2hi x)
    have hdetQs : Qs.det = (d ^ 2 / (d ^ 2 - 1)) ^ N * ((1 - 2 / (d + 1)) * Qr.det) := by
      have := det_rank_one Qr ar (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) hnr0.ne'
      rw [← hur] at this
      rw [← hnr] at this
      rw [hQs_eq]; exact this
    have hdetQr : 0 < Qr.det := lt_of_lt_of_le (pow_pos hℓ _) (det_ge_of_ge_smul_one Qr hQrs hℓ hQℓ)
    have hfac := step_factor N hd
    rw [← hd_def, ← hβv] at hfac
    calc (castM Q2).det ≤ ((1 + 3 * β) • Qs).det := hmono.2
      _ = (1 + 3 * β) ^ N * ((d ^ 2 / (d ^ 2 - 1)) ^ N * (1 - 2 / (d + 1))) * Qr.det := by
          rw [det_smul, hdetQs]; ring
      _ ≤ (2 * d + 1) / (2 * d + 2) * Qr.det := mul_le_mul_of_nonneg_right hfac hdetQr.le
  · -- containment
    intro y hy hcut
    have h1 := central_cut hQrs hd2 hnr0 hy hcut
    rw [← hur, ← hnr, ← hQs_eq] at h1
    -- square root facts
    obtain ⟨hs0, hs1, hs2⟩ := sqrtLow_spec p hn
    set sq := sqrtLow p (a ⬝ᵥ Q *ᵥ a) with hsq
    set s : ℝ := (sq : ℝ) with hs
    have hs0' : 0 < s := by rw [hs]; exact_mod_cast hs0
    have hs1' : s ^ 2 ≤ nr := by rw [hs, hnq]; exact_mod_cast hs1
    have hs2' : nr ≤ (s * (1 + 1 / 2 ^ p)) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hs2
      push_cast at this; rw [hs, hnq]; exact this
    set sr := Real.sqrt nr with hsr
    have hsr0 : 0 < sr := Real.sqrt_pos.mpr hnr0
    have hsr2 : sr ^ 2 = nr := Real.sq_sqrt hnr0.le
    have hssr : s ≤ sr := Real.le_sqrt_of_sq_le hs1'
    have hsrs : sr ≤ s * (1 + 1 / 2 ^ p) := by
      rw [hsr]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hs2'⟩
    set μ : ℝ := 1 / ((d + 1) * sr) with hμ
    set c1 : σ → ℝ := castV c + μ • ur with hc1
    set c2 : σ → ℚ := fun i => dyRound p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) with hc2
    set δ1 : σ → ℝ := (1 / ((d + 1) * s) - μ) • ur with hδ1
    set δ2 : σ → ℝ := castV c2 - (castV c + (1 / ((d + 1) * s)) • ur) with hδ2
    have hc2eq : castV c2 = c1 + (δ1 + δ2) := by
      rw [hc1, hδ1, hδ2]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hurq : ∀ i, ur i = (((Q *ᵥ a) i : ℚ) : ℝ) := by
      intro i; rw [hur, hQr, har, castM_mulVec]; rfl
    have hδ2b : ∀ i, |δ2 i| ≤ 1 / 2 ^ p := by
      intro i
      have := abs_dyRound_sub p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq))
      have e : δ2 i = ((dyRound p (c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) : ℚ) : ℝ) -
          (((c i + (Q *ᵥ a) i / (((N : ℚ) + 1) * sq)) : ℚ) : ℝ) := by
        rw [hδ2]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castV, hc2,
          hurq i, hs, hd_def]
        push_cast; ring
      rw [e]; exact this
    have hε2 : ∀ x, (x ⬝ᵥ δ2) ^ 2 ≤ (β / 6) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      have h := dot_sq_le_of_abs x δ2 (by positivity) hδ2b
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      have h2 : (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) ≤ (β / 6) ^ 2 * (ℓ / 4) * (x ⬝ᵥ x) := by
        have := mul_le_mul_of_nonneg_right hB hxx
        calc (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) = d * (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ x) := by ring
          _ ≤ _ := this
      have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) (sq_nonneg (β / 6))
      have h' : (x ⬝ᵥ δ2) ^ 2 ≤ (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) := h
      calc (x ⬝ᵥ δ2) ^ 2 ≤ (1 / 2 ^ p : ℝ) ^ 2 * (d * (x ⬝ᵥ x)) := h'
        _ ≤ (β / 6) ^ 2 * (ℓ / 4) * (x ⬝ᵥ x) := h2
        _ = (β / 6) ^ 2 * (ℓ / 4 * (x ⬝ᵥ x)) := by ring
        _ ≤ _ := h3
    clear_value δ2 c2 c1
    clear_value μ δ1 sr s sq
    have hε1 : ∀ x, (x ⬝ᵥ δ1) ^ 2 ≤ (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      have e : x ⬝ᵥ δ1 = (sr - s) / ((d + 1) * s * sr) * (x ⬝ᵥ ur) := by
        rw [hδ1, dotProduct_smul, smul_eq_mul, hμ]; field_simp
      rw [e, mul_pow]
      have hg := hcs x
      rw [← hsr2] at hg
      have hq := hg4 x
      have hQx := hQpsd x
      have hr1 : (sr - s) / s ≤ 1 / 2 ^ p := by
        rw [div_le_iff₀ hs0']
        have : s * (1 + 1 / 2 ^ p) = s + 1 / 2 ^ p * s := by ring
        linarith
      have hr0 : 0 ≤ (sr - s) / s := div_nonneg (by linarith) hs0'.le
      have hr2 : ((sr - s) / s) ^ 2 ≤ (1 / 2 ^ p) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
      have e2 : ((sr - s) / ((d + 1) * s * sr)) ^ 2 * (x ⬝ᵥ ur) ^ 2 =
          ((sr - s) / s) ^ 2 * ((x ⬝ᵥ ur) ^ 2 / sr ^ 2) / (d + 1) ^ 2 := by
        field_simp
      rw [e2]
      have hu : (x ⬝ᵥ ur) ^ 2 / sr ^ 2 ≤ x ⬝ᵥ Qr *ᵥ x := by
        rw [div_le_iff₀ (by positivity)]; exact hg
      have hd1 : (4 : ℝ) ≤ (d + 1) ^ 2 :=
        calc (4 : ℝ) ≤ 3 ^ 2 := by norm_num
          _ ≤ (d + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (by positivity)]
      have hqs0 := hQs_nonneg x
      have hA2 : 0 ≤ (x ⬝ᵥ ur) ^ 2 / sr ^ 2 := by positivity
      calc ((sr - s) / s) ^ 2 * ((x ⬝ᵥ ur) ^ 2 / sr ^ 2)
          ≤ (1 / 2 ^ p) ^ 2 * (4 * (x ⬝ᵥ Qs *ᵥ x)) :=
            mul_le_mul hr2 (hu.trans hq) hA2 (by positivity)
        _ = (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) * 4 := by ring
        _ ≤ (1 / 2 ^ p) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) * (d + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hd1 (by positivity)
    have hδ : ∀ x, (x ⬝ᵥ (δ1 + δ2)) ^ 2 ≤ (1 / 2 ^ p + β / 6) ^ 2 * (x ⬝ᵥ Qs *ᵥ x) := by
      intro x
      rw [dotProduct_add]
      exact sq_add_le_of_sq (by positivity) (by positivity) (hQs_nonneg x) (hε1 x) (hε2 x)
    have hsh := ell_shift (by positivity) h1 hδ
    intro x
    rw [hc2eq]
    have h2 := hsh x
    have hε : (1 + (1 / 2 ^ p + β / 6)) ^ 2 ≤ 1 + β :=
      eps_bound (by positivity) hβ0.le hβ1 hC
    have h3 := mul_le_mul_of_nonneg_right hε (hQs_nonneg x)
    have h4 := hQ2lo x
    exact h2.trans (h3.trans h4)

end SDPProof

namespace SDPProof
theorem prec_ok (N T t : ℕ) (hNpos : 1 ≤ N) (ht : t < T) {R2 : ℝ} (hR : 1 ≤ R2) :
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ≤ (1 / (12 * (N : ℝ) ^ 2)) * (R2 / 4 ^ t / 4) ∧
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ^ 2 ≤ ((1 / (12 * (N : ℝ) ^ 2)) / 6) ^ 2 * (R2 / 4 ^ t / 4) ∧
    (1 : ℝ) / 2 ^ (2 * T + 16 + 5 * N) ≤ (1 / (12 * (N : ℝ) ^ 2)) / 6 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h4T : (4 : ℝ) ^ (t + 1) ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) ht
  have hℓ : 1 / (4 : ℝ) ^ T ≤ R2 / 4 ^ t / 4 := by
    rw [div_div, ← pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) (t + 1)]
  have h22 : (2 : ℝ) ^ (2 * T + 16 + 5 * N) = 4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  have hpow : ∀ m : ℕ, (N : ℝ) ^ m ≤ (2 ^ N) ^ m := fun m => pow_le_pow_left₀ (by positivity) hN2 m
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hT : (0 : ℝ) < 4 ^ T := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) := by
          rw [h22]; ring
      _ ≤ (1 / (12 * (N : ℝ) ^ 2)) * (1 / 4 ^ T) := by
          rw [div_le_iff₀ (by positivity)]
          have h3 := hpow 3
          have : (12 : ℝ) * N ^ 3 ≤ 2 ^ 16 * (2 ^ N) ^ 5 := by
            have : ((2 : ℝ) ^ N) ^ 3 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
            nlinarith
          field_simp
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)
  · calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ^ 2 = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) ^ 2 := by
          rw [h22]; ring
      _ ≤ ((1 / (12 * (N : ℝ) ^ 2)) / 6) ^ 2 * (1 / 4 ^ T) := by
          rw [div_le_iff₀ (by positivity)]
          have h5 := hpow 5
          have h4T1 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
          have : (5184 : ℝ) * N ^ 5 ≤ (2 ^ 16 * (2 ^ N) ^ 5) ^ 2 := by
            have hx : (1 : ℝ) ≤ (2 ^ N) ^ 5 := one_le_pow₀ h2N
            have : ((2 : ℝ) ^ N) ^ 5 ≤ ((2 ^ N) ^ 5) ^ 2 := by nlinarith
            nlinarith
          field_simp
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)
  · rw [h22, show (1 / (12 * (N : ℝ) ^ 2)) / 6 = 1 / (72 * N ^ 2) by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have h2 := hpow 2
    have h4T1 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
    have : ((2 : ℝ) ^ N) ^ 2 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
    nlinarith


theorem sq_sum_abs_ge {σ : Type} [Fintype σ] (x : σ → ℝ) : x ⬝ᵥ x ≤ (∑ i, |x i|) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  unfold dotProduct
  refine Finset.sum_le_sum fun i _ => ?_
  have : x i * x i = |x i| * |x i| := by rw [abs_mul_abs_self]
  rw [this]
  exact Finset.single_le_sum (f := fun j => |x i| * |x j|) (fun j _ => by positivity)
    (Finset.mem_univ i)

theorem box_quad {σ : Type} [Fintype σ] (y0 c : σ → ℝ) (Q : Matrix σ σ ℝ) {θ s0 : ℝ}
    (hs0 : 0 ≤ s0)
    (h : ∀ z : σ → ℝ, (∀ l, |z l| ≤ s0) → InEll c Q (fun l => (1 - θ) * y0 l + θ * z l)) :
    ∀ x, (θ * s0) ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x := by
  intro x
  set zp : σ → ℝ := fun l => if 0 ≤ x l then s0 else -s0
  have hzp : ∀ l, |zp l| ≤ s0 := fun l => by
    simp only [zp]; split_ifs <;> simp [abs_of_nonneg hs0]
  have hzm : ∀ l, |(-zp) l| ≤ s0 := fun l => by simpa using hzp l
  have h1 := h zp hzp x
  have h2 := h (-zp) hzm x
  have hxz : x ⬝ᵥ zp = s0 * ∑ i, |x i| := by
    unfold dotProduct; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zp]; split_ifs with hx
    · rw [abs_of_nonneg hx]; ring
    · rw [abs_of_neg (not_le.mp hx)]; ring
  set A := x ⬝ᵥ ((fun l => (1 - θ) * y0 l) - c)
  have e1 : x ⬝ᵥ ((fun l => (1 - θ) * y0 l + θ * zp l) - c) = A + θ * (x ⬝ᵥ zp) := by
    simp only [A, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have e2 : x ⬝ᵥ ((fun l => (1 - θ) * y0 l + θ * (-zp) l) - c) = A - θ * (x ⬝ᵥ zp) := by
    simp only [A, dotProduct, Pi.sub_apply, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at h1; rw [e2] at h2
  have hB : (θ * (x ⬝ᵥ zp)) ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by nlinarith
  rw [hxz] at hB
  have hs := sq_sum_abs_ge x
  calc (θ * s0) ^ 2 * (x ⬝ᵥ x) ≤ (θ * s0) ^ 2 * (∑ i, |x i|) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (θ * (s0 * ∑ i, |x i|)) ^ 2 := by ring
    _ ≤ _ := hB
end SDPProof

-- ===== Part1 =====

open Matrix

namespace RecGaussColoring.Main.T15.T15S

open SDPProof

/-! ### Reading the adjacency back from the encoding -/

theorem getD_flatMap {α β : Type} (g : α → List β) (n : ℕ) (hg : ∀ a, (g a).length = n) (d : β) :
    ∀ (l : List α) (k j : ℕ) (hk : k < l.length), j < n →
      (l.flatMap g).getD (k * n + j) d = (g (l[k]'hk)).getD j d := by
  intro l
  induction l with
  | nil => intro k j hk; simp at hk
  | cons a l ih =>
    intro k j hk hj
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      simp only [zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by rw [hg]; exact hj)]
      rfl
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      rw [List.getD_append_right _ _ _ _ (by rw [hg]; nlinarith)]
      rw [hg]
      have : (k + 1) * n + j - n = k * n + j := by
        rw [add_mul, one_mul]; omega
      rw [this, ih k j hk' hj]
      rfl

theorem adjOf_encGraph (I : Graph3) (i j : Fin I.n) :
    adjOf (encGraph I) I.n i j = true ↔ I.G.Adj i j := by
  classical
  unfold adjOf encGraph
  have hrow : ∀ a : Fin I.n,
      ((List.finRange I.n).map fun b => if I.G.Adj a b then (1 : ℤ) else 0).length = I.n := by
    intro a; simp
  have h1 : (1 + i.val * I.n + j.val) = (i.val * I.n + j.val) + 1 := by ring
  rw [h1]
  simp only [List.getD_cons_succ]
  rw [getD_flatMap _ I.n hrow 0 (List.finRange I.n) i.val j.val (by simp) j.isLt]
  simp only [List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_finRange]
  by_cases h : I.G.Adj i j <;> simp [h]

theorem edge_adjOf (I : Graph3) (i j : Fin I.n) :
    edge (adjOf (encGraph I) I.n) i j = true ↔ I.G.Adj i j := by
  unfold edge
  have h1 := adjOf_encGraph I i j
  have h2 := adjOf_encGraph I j i
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with h3 | h3
    · exact h1.mp h3
    · exact (h2.mp h3).symm
  · intro h
    have hne : i ≠ j := I.G.ne_of_adj h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hne, Or.inl (h1.mpr h)⟩

/-! ### Sums over ordered pairs -/

theorem sum_pair_eq {n : ℕ} (g : Fin n → Fin n → ℝ) :
    ∑ p : Pair n, g p.1.1 p.1.2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
  rw [← Finset.sum_product' (f := fun i j => if i < j then g i j else 0)]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.univ_product_univ]
  rw [Finset.subtype_univ]

theorem sum_sq_split {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ p : Pair n, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  have hpt : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have e1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j else 0) +
      ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, ∑ j, (if i = j then f i j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hpt i j
  have e2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) :=
    Finset.sum_comm
  have e3 : ∑ i, ∑ j, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [e1, e2, e3, Finset.sum_add_distrib, sum_pair_eq (fun i j => f i j),
    sum_pair_eq (fun i j => f j i)]
  ring

end RecGaussColoring.Main.T15.T15S

-- ===== Part2 =====

open Matrix

namespace RecGaussColoring.Main.T15.T15S

open SDPProof

variable {n : ℕ}

theorem edge_symm (adj : Fin n → Fin n → Bool) (i j : Fin n) : edge adj i j = edge adj j i := by
  unfold edge
  rw [Bool.or_comm]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h']

/-- Real version of `gram`. -/
noncomputable def gramR (adj : Fin n → Fin n → Bool) (y : Pair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then 1
    else if edge adj i j then -1 / 2
    else if h : i < j then y ⟨(i, j), h⟩
    else if h' : j < i then y ⟨(j, i), h'⟩
    else 0

theorem shifted_cast (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) :
    (shifted adj y).map (fun q : ℚ => (q : ℝ)) =
      gramR adj (castV y) + ((eta n : ℚ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [Matrix.map_apply, shifted, gram, gramR, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, castV]
  split_ifs <;> push_cast <;> ring

/-- The pair term of the quadratic form. -/
noncomputable def pairTerm (adj : Fin n → Fin n → Bool) (y : Pair n → ℝ) (x : Fin n → ℝ) :
    Pair n → ℝ :=
  fun p => 2 * x p.1.1 * x p.1.2 * (if edge adj p.1.1 p.1.2 then -1 / 2 else y p)

theorem dot_mulVec_eq (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_gramR (adj : Fin n → Fin n → Bool) (y : Pair n → ℝ) (η : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (gramR adj y + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
      (1 + η) * (x ⬝ᵥ x) + ∑ p, pairTerm adj y x p := by
  rw [dot_mulVec_eq, sum_sq_split]
  congr 1
  · simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gramR]; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨i, j⟩, hij⟩ := p
    simp only at hij ⊢
    have hne : i ≠ j := hij.ne
    have hne' : j ≠ i := hij.ne'
    have hnlt : ¬ j < i := not_lt.mpr hij.le
    simp only [pairTerm, gramR, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hne, hne', if_false, hij, dif_pos, hnlt, dif_neg, not_false_eq_true]
    rw [edge_symm adj j i]
    split_ifs <;> ring

theorem cut_identity (adj : Fin n → Fin n → Bool) (η : ℝ) (x : Fin n → ℚ) (y c : Pair n → ℝ) :
    castV x ⬝ᵥ (gramR adj y + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ castV x -
      castV x ⬝ᵥ (gramR adj c + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ castV x =
      castV (cutVec adj x) ⬝ᵥ (y - c) := by
  rw [quad_gramR, quad_gramR]
  simp only [dotProduct, pairTerm, castV, cutVec, Pi.sub_apply]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> push_cast <;> ring

/-! ### The coloring Gram matrix -/

/-- Inner products of three unit vectors at mutual angles `120°`. -/
noncomputable def K (a b : Fin 3) : ℝ := if a = b then 1 else -1 / 2

theorem K_symm (a b : Fin 3) : K a b = K b a := by
  unfold K; by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    simp [h, h']

noncomputable def wv : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -(Real.sqrt 3 / 2)]]

theorem K_eq (a b : Fin 3) : K a b = ∑ k, wv a k * wv b k := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;> simp [K, wv, Fin.sum_univ_two] <;> nlinarith [hs]

theorem color_psd (χ : Fin n → Fin 3) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * K (χ i) (χ j) := by
  have e : ∑ i, ∑ j, x i * x j * K (χ i) (χ j) =
      ∑ k, (∑ i, x i * wv (χ i) k) * (∑ j, x j * wv (χ j) k) := by
    calc ∑ i, ∑ j, x i * x j * K (χ i) (χ j)
        = ∑ i, ∑ j, ∑ k, (x i * wv (χ i) k) * (x j * wv (χ j) k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [K_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ j, (x i * wv (χ i) k) * (x j * wv (χ j) k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (x i * wv (χ i) k) * (x j * wv (χ j) k) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul_sum]
  rw [e]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- The coordinates of the coloring Gram matrix. -/
noncomputable def ystar (χ : Fin n → Fin 3) : Pair n → ℝ := fun p => K (χ p.1.1) (χ p.1.2)

/-- The linear coefficient of the perturbation. -/
noncomputable def acoef (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) : Pair n → ℝ :=
  fun p => if edge adj p.1.1 p.1.2 then 0 else 2 * x p.1.1 * x p.1.2

theorem quad_ystar (adj : Fin n → Fin n → Bool) (χ : Fin n → Fin 3)
    (hχ : ∀ i j, edge adj i j = true → χ i ≠ χ j) (η : ℝ) (x : Fin n → ℝ) (z : Pair n → ℝ) :
    x ⬝ᵥ (gramR adj (ystar χ + z) + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
      (∑ i, ∑ j, x i * x j * K (χ i) (χ j)) + η * (x ⬝ᵥ x) + ∑ p, acoef adj x p * z p := by
  rw [quad_gramR, sum_sq_split (fun i j => x i * x j * K (χ i) (χ j))]
  have hdiag : ∑ i, x i * x i * K (χ i) (χ i) = x ⬝ᵥ x := by
    simp [dotProduct, K]
  rw [hdiag]
  have hp : ∀ p : Pair n, pairTerm adj (ystar χ + z) x p =
      (x p.1.1 * x p.1.2 * K (χ p.1.1) (χ p.1.2) + x p.1.2 * x p.1.1 * K (χ p.1.2) (χ p.1.1)) +
        acoef adj x p * z p := by
    intro p
    simp only [pairTerm, acoef, ystar, Pi.add_apply]
    rw [K_symm (χ p.1.2)]
    split_ifs with he
    · have hne := hχ _ _ he
      simp [K, hne]; ring
    · ring
  simp_rw [hp, Finset.sum_add_distrib]
  ring

theorem sum_pair_sq_le (x : Fin n → ℝ) :
    ∑ p : Pair n, 2 * (x p.1.1 ^ 2 * x p.1.2 ^ 2) ≤ (x ⬝ᵥ x) ^ 2 := by
  have h := sum_sq_split (fun i j => x i ^ 2 * x j ^ 2)
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have e : (x ⬝ᵥ x) ^ 2 = ∑ i, ∑ j, x i ^ 2 * x j ^ 2 := by
    rw [hxx, sq, Finset.sum_mul_sum]
  rw [e, h]
  have : ∀ p : Pair n, x p.1.1 ^ 2 * x p.1.2 ^ 2 + x p.1.2 ^ 2 * x p.1.1 ^ 2 =
      2 * (x p.1.1 ^ 2 * x p.1.2 ^ 2) := fun p => by ring
  simp_rw [this]
  have : 0 ≤ ∑ i, x i ^ 2 * x i ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem perturb_bound (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) (z : Pair n → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hz : ∑ p, z p ^ 2 ≤ (η / 2) ^ 2) :
    -(η * (x ⬝ᵥ x)) ≤ ∑ p, acoef adj x p * z p := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (acoef adj x) z
  have ha : ∑ p, acoef adj x p ^ 2 ≤ 2 * (x ⬝ᵥ x) ^ 2 := by
    have h1 : ∀ p, acoef adj x p ^ 2 ≤ 2 * (2 * (x p.1.1 ^ 2 * x p.1.2 ^ 2)) := by
      intro p; simp only [acoef]; split_ifs
      · have : 0 ≤ x p.1.1 ^ 2 * x p.1.2 ^ 2 := by positivity
        nlinarith
      · nlinarith
    calc ∑ p, acoef adj x p ^ 2 ≤ ∑ p : Pair n, 2 * (2 * (x p.1.1 ^ 2 * x p.1.2 ^ 2)) :=
          Finset.sum_le_sum fun p _ => h1 p
      _ = 2 * ∑ p : Pair n, 2 * (x p.1.1 ^ 2 * x p.1.2 ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 2 * (x ⬝ᵥ x) ^ 2 := by linarith [sum_pair_sq_le x]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsq : (∑ p, acoef adj x p * z p) ^ 2 ≤ (η * (x ⬝ᵥ x)) ^ 2 := by
    have hA0 : 0 ≤ ∑ p, acoef adj x p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hz0 : 0 ≤ ∑ p, z p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    calc (∑ p, acoef adj x p * z p) ^ 2 ≤ (∑ p, acoef adj x p ^ 2) * ∑ p, z p ^ 2 := hcs
      _ ≤ (2 * (x ⬝ᵥ x) ^ 2) * (η / 2) ^ 2 :=
          mul_le_mul ha hz hz0 (by positivity)
      _ ≤ (η * (x ⬝ᵥ x)) ^ 2 := by nlinarith [sq_nonneg (η * (x ⬝ᵥ x))]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).1

theorem feasible_ball (adj : Fin n → Fin n → Bool) (χ : Fin n → Fin 3)
    (hχ : ∀ i j, edge adj i j = true → χ i ≠ χ j) {η : ℝ} (hη : 0 ≤ η) (z : Pair n → ℝ)
    (hz : ∑ p, z p ^ 2 ≤ (η / 2) ^ 2) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (gramR adj (ystar χ + z) + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x := by
  rw [quad_ystar adj χ hχ]
  have := color_psd χ x
  have := perturb_bound adj x z hη hz
  linarith

end RecGaussColoring.Main.T15.T15S

-- ===== Part3 =====

open Matrix

namespace RecGaussColoring.Main.T15.T15S

open SDPProof
open STOC2027BoolCSP.Approximation.SDPSolver (psdWitness cutUpdate slack)

variable {n : ℕ}

theorem gram_symm (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) : (gram adj y)ᵀ = gram adj y := by
  ext i j
  simp only [transpose_apply, gram]
  rw [edge_symm adj j i]
  rcases lt_trichotomy i j with h | h | h
  · have h1 : j ≠ i := h.ne'
    have h2 : i ≠ j := h.ne
    have h3 : ¬ j < i := not_lt.mpr h.le
    simp [h, h1, h2, h3]
  · subst h; rfl
  · have h1 : j ≠ i := h.ne
    have h2 : i ≠ j := h.ne'
    have h3 : ¬ i < j := not_lt.mpr h.le
    simp [h, h1, h2, h3]

theorem shifted_symm (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) :
    (shifted adj y)ᵀ = shifted adj y := by
  unfold shifted
  rw [transpose_add, gram_symm, transpose_smul, transpose_one]

theorem shifted_isSymm (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) : (shifted adj y).IsSymm :=
  shifted_symm adj y

theorem quad_cast (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    castV x ⬝ᵥ (A.map (fun q : ℚ => (q : ℝ))) *ᵥ castV x = ((x ⬝ᵥ A *ᵥ x : ℚ) : ℝ) := by
  have : A.map (fun q : ℚ => (q : ℝ)) = castM A := rfl
  rw [this, castM_mulVec, castV_dot]

/-- A ball inside an ellipsoid bounds its shape matrix from below. -/
theorem ball_quad {σ : Type} [Fintype σ] (y0 c : σ → ℝ) (Q : Matrix σ σ ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : σ → ℝ, z ⬝ᵥ z ≤ r ^ 2 → InEll c Q (y0 + z)) :
    ∀ x, r ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x := by
  intro x
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h0 := h 0 (by simp; positivity) x
  rcases hxx.eq_or_lt with hx0 | hxpos
  · rw [← hx0, mul_zero]; exact le_trans (sq_nonneg _) h0
  set s := Real.sqrt (x ⬝ᵥ x) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hxpos
  have hss : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hxx
  set z : σ → ℝ := (r / s) • x with hz
  have hzz : z ⬝ᵥ z = r ^ 2 := by
    rw [hz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hss]
    field_simp
  have hxz : x ⬝ᵥ z = r * s := by
    rw [hz, dotProduct_smul, smul_eq_mul, ← hss]; field_simp
  have h1 := h z hzz.le x
  have h2 := h (-z) (by rw [neg_dotProduct, dotProduct_neg, neg_neg, hzz]) x
  set A := x ⬝ᵥ (y0 - c)
  have e1 : x ⬝ᵥ (y0 + z - c) = A + r * s := by
    rw [show y0 + z - c = (y0 - c) + z by abel, dotProduct_add, hxz]
  have e2 : x ⬝ᵥ (y0 + -z - c) = A - r * s := by
    rw [show y0 + -z - c = (y0 - c) - z by abel, dotProduct_sub, hxz]
  rw [e1] at h1; rw [e2] at h2
  have : (r * s) ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by nlinarith
  calc r ^ 2 * (x ⬝ᵥ x) = (r * s) ^ 2 := by rw [← hss]; ring
    _ ≤ _ := this

theorem card_pair_ge_two (hn : 3 ≤ n) : 2 ≤ Fintype.card (Pair n) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h2 : 2 < n := by omega
  let a : Pair n := ⟨(⟨0, h0⟩, ⟨1, h1⟩), Fin.mk_lt_mk.mpr (by norm_num)⟩
  let b : Pair n := ⟨(⟨0, h0⟩, ⟨2, h2⟩), Fin.mk_lt_mk.mpr (by norm_num)⟩
  have hab : a ≠ b := by
    intro e
    have := congrArg (fun p : Pair n => p.1.2.val) e
    simp [a, b] at this
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

theorem step_found (adj : Fin n → Fin n → Bool) (p : ℕ) (st : EState n) (y : Pair n → ℚ)
    (h : st.found = some y) : sdpStep adj p st = st := by
  simp [sdpStep, h]

theorem step_rec (adj : Fin n → Fin n → Bool) (p : ℕ) (st : EState n) (h : st.found = none)
    (hw : psdWitness n (shifted adj st.c) = none) : (sdpStep adj p st).found = some st.c := by
  simp [sdpStep, h, hw]

theorem step_cut (adj : Fin n → Fin n → Bool) (p : ℕ) (st : EState n) (x : Fin n → ℚ)
    (h : st.found = none) (hw : psdWitness n (shifted adj st.c) = some x) :
    sdpStep adj p st = ⟨(cutUpdate p st.c st.Q (cutVec adj x)).1,
      (cutUpdate p st.c st.Q (cutVec adj x)).2, none⟩ := by
  simp [sdpStep, h, hw]

theorem abs_K_le (a b : Fin 3) : |K a b| ≤ 1 := by
  unfold K; split_ifs <;> norm_num

/-- The ellipsoid method finds a feasible center within `iters n` iterations. -/
theorem sdp_found (adj : Fin n → Fin n → Bool) (hn : 3 ≤ n) (χ : Fin n → Fin 3)
    (hχ : ∀ i j, edge adj i j = true → χ i ≠ χ j) :
    ∃ y, ((sdpStep adj (prec n))^[iters n] (initE n)).found = some y ∧
      psdWitness n (shifted adj y) = none := by
  set p := prec n with hp
  set T := iters n with hT
  set st : ℕ → EState n := fun t => (sdpStep adj p)^[t] (initE n) with hst
  have hsucc : ∀ t, st (t + 1) = sdpStep adj p (st t) := fun t => by
    simp only [hst]; rw [Function.iterate_succ_apply']
  have hst0 : st 0 = initE n := rfl
  have hgoal : ((sdpStep adj (prec n))^[iters n] (initE n)) = st T := rfl
  rw [hgoal]
  -- found centres are feasible
  have hok : ∀ t y, (st t).found = some y → psdWitness n (shifted adj y) = none := by
    intro t
    induction t with
    | zero => intro y h; simp [hst0, initE] at h
    | succ t ih =>
      intro y h
      rcases hf : (st t).found with _ | y'
      · rcases hw : psdWitness n (shifted adj (st t).c) with _ | x
        · rw [hsucc, step_rec adj p (st t) hf hw] at h
          cases h; exact hw
        · rw [hsucc, step_cut adj p (st t) x hf hw] at h
          simp at h
      · rw [hsucc, step_found adj p (st t) y' hf] at h
        exact ih y h
  have hpersist : ∀ t k y, (st t).found = some y → (st (t + k)).found = some y := by
    intro t k y h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [← add_assoc, hsucc, step_found adj p _ y ih]; exact ih
  rcases hT' : (st T).found with _ | y
  swap
  · exact ⟨y, rfl, hok T y hT'⟩
  exfalso
  have hnone : ∀ t, t ≤ T → (st t).found = none := by
    intro t ht
    rcases h : (st t).found with _ | y
    · rfl
    · have := hpersist t (T - t) y h
      rw [Nat.add_sub_cancel' ht, hT'] at this
      cases this
  -- parameters
  set N := dimP n with hN
  have hcardN : Fintype.card (Pair n) = N := rfl
  have hN2 : 2 ≤ N := card_pair_ge_two hn
  have hpN : p = 2 * T + 16 + 5 * N := rfl
  have hTK : T = (2 * N + 2) * (N * (Nat.log 2 ⌈volRatio n⌉₊ + 1)) := rfl
  set η : ℝ := ((eta n : ℚ) : ℝ) with hη
  have hηpos : 0 < η := by rw [hη]; unfold eta; push_cast; positivity
  have hη1 : η ≤ 1 := by
    rw [hη]; unfold eta; push_cast
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    nlinarith
  set r : ℝ := ((ballRad n : ℚ) : ℝ) with hr
  have hrη : r = η / 2 := by rw [hr, hη]; unfold ballRad; push_cast; ring
  have hrpos : 0 < r := by rw [hrη]; positivity
  set ys : Pair n → ℝ := ystar χ with hys
  set S : (Pair n → ℝ) → Prop := fun y => ∃ z : Pair n → ℝ, z ⬝ᵥ z ≤ r ^ 2 ∧ y = ys + z with hS
  have hSfeas : ∀ y, S y → ∀ x : Fin n → ℝ,
      0 ≤ x ⬝ᵥ (gramR adj y + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x := by
    rintro y ⟨z, hz, rfl⟩ x
    refine feasible_ball adj χ hχ hηpos.le z ?_ x
    have : ∑ p, z p ^ 2 = z ⬝ᵥ z := by simp [dotProduct, sq]
    rw [this, ← hrη]; exact hz
  have hys_in : S ys := ⟨0, by simp; positivity, by simp⟩
  set R2 : ℝ := ((initRadSq n : ℚ) : ℝ) with hR2
  have hR2v : R2 = 4 * N + 4 := by rw [hR2]; unfold initRadSq; push_cast; rfl
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hR21 : 1 ≤ R2 := by rw [hR2v]; linarith
  set γ : ℝ := (2 * (N : ℝ) + 1) / (2 * N + 2) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hslack : (slack (Fintype.card (Pair n)) : ℝ) = 1 / (12 * (N : ℝ) ^ 2) := by
    rw [hcardN]; simp [slack]
  have hinv : ∀ t, t ≤ T → (st t).Qᵀ = (st t).Q ∧
      (∀ x, R2 / 4 ^ t * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (st t).Q *ᵥ x) ∧
      (castM (st t).Q).det ≤ γ ^ t * R2 ^ N ∧
      ∀ y, S y → InEll (castV (st t).c) (castM (st t).Q) y := by
    intro t
    induction t with
    | zero =>
      intro _
      have hQ0 : castM (st 0).Q = R2 • (1 : Matrix (Pair n) (Pair n) ℝ) := by
        ext i j
        simp only [hst0, initE, castM, Matrix.map_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [hR2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hst0, initE]
      · intro x; rw [hQ0]; simp [smul_mulVec, one_mulVec, dotProduct_smul]
      · rw [hQ0, det_smul, det_one, hcardN]; simp
      · rintro y ⟨z, hz, rfl⟩ x
        rw [hQ0]
        have hc0 : castV (st 0).c = 0 := by
          funext l; simp [hst0, initE, castV]
        rw [hc0, sub_zero]
        have hzb : ∀ l, |z l| ≤ 1 := by
          intro l
          have h1 : z l ^ 2 ≤ z ⬝ᵥ z := by
            have := Finset.single_le_sum (f := fun q => z q * z q)
              (fun q _ => mul_self_nonneg (z q)) (Finset.mem_univ l)
            simpa [dotProduct, sq] using this
          have h2 : r ^ 2 ≤ 1 := by rw [hrη]; nlinarith
          have h3 : z l ^ 2 ≤ 1 ^ 2 := by nlinarith
          exact abs_le.mpr (abs_le_of_sq_le_sq' h3 zero_le_one)
        have hyb : ∀ l, |(ys + z) l| ≤ 2 := by
          intro l
          simp only [Pi.add_apply, hys, ystar]
          have := abs_K_le (χ l.1.1) (χ l.1.2)
          have := hzb l
          calc |K (χ l.1.1) (χ l.1.2) + z l| ≤ |K (χ l.1.1) (χ l.1.2)| + |z l| := abs_add_le _ _
            _ ≤ 2 := by linarith
        have h1 := dot_sq_le_of_abs x (ys + z) (by norm_num) hyb
        have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hcardN] at h1
        have h5 : 2 ^ 2 * ((N : ℝ) * (x ⬝ᵥ x)) ≤ R2 * (x ⬝ᵥ x) := by
          rw [hR2v]; nlinarith
        linarith
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hℓ : 0 < R2 / 4 ^ t := by positivity
      obtain ⟨hA, hB, hC'⟩ := prec_ok N T t (by omega) (by omega) hR21
      rw [← hpN] at hA hB hC'
      rw [← hslack] at hA hB hC'
      have hR4 : R2 / 4 ^ t / 4 = R2 / 4 ^ (t + 1) := by rw [pow_succ]; ring
      have hft := hnone t (by omega)
      rcases hw : psdWitness n (shifted adj (st t).c) with _ | v
      · exfalso
        have := hnone (t + 1) ht
        rw [hsucc, step_rec adj p (st t) hft hw] at this
        cases this
      rw [hsucc, step_cut adj p (st t) v hft hw]
      set a := cutVec adj v with ha_def
      have hpos : ∀ y, S y → 0 < castV a ⬝ᵥ (y - castV (st t).c) := by
        intro y hy
        have hneg := psdWitness_some n _ (shifted_isSymm adj (st t).c) v hw
        have hq := cut_identity adj η v y (castV (st t).c)
        have hy0 := hSfeas y hy (castV v)
        have hc : castV v ⬝ᵥ (gramR adj (castV (st t).c) + η • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            castV v = ((v ⬝ᵥ shifted adj (st t).c *ᵥ v : ℚ) : ℝ) := by
          rw [hη, ← shifted_cast, quad_cast]
        have hneg' : ((v ⬝ᵥ shifted adj (st t).c *ᵥ v : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
        rw [← hq]; linarith
      have ha : a ≠ 0 := by
        intro h0
        have := hpos _ hys_in
        rw [h0] at this
        have hz : castV (0 : Pair n → ℚ) = 0 := by funext l; simp [castV]
        rw [hz, zero_dotProduct] at this
        exact lt_irrefl _ this
      obtain ⟨g1, g2, g3, g4⟩ := cut_step p (st t).c (st t).Q a (by rw [hcardN]; exact hN2) h1 hℓ
        h2 ha hA hB hC'
      refine ⟨g1, fun x => by rw [← hR4]; exact g2 x, ?_, fun y hy => g4 y (h4 y hy) (hpos y hy).le⟩
      rw [hcardN] at g3
      calc _ ≤ γ * (castM (st t).Q).det := g3
        _ ≤ γ * (γ ^ t * R2 ^ N) := mul_le_mul_of_nonneg_left h3 hγ0
        _ = γ ^ (t + 1) * R2 ^ N := by ring
  -- the final volume contradiction
  obtain ⟨h1, _, h3, h4⟩ := hinv T le_rfl
  have hq := ball_quad ys (castV (st T).c) (castM (st T).Q) hrpos.le
    (fun z hz => h4 _ ⟨z, hz, rfl⟩)
  have hQTs : (castM (st T).Q)ᵀ = castM (st T).Q := by
    ext i j; simp only [castM, Matrix.transpose_apply, Matrix.map_apply]
    rw [← Matrix.transpose_apply (st T).Q i j, h1]
  have hdetlo := det_ge_of_ge_smul_one (castM (st T).Q) hQTs (by positivity) hq
  rw [hcardN] at hdetlo
  set L := Nat.log 2 ⌈volRatio n⌉₊ + 1 with hL
  set K' := N * L with hK
  have hTK' : T = (2 * N + 2) * K' := hTK
  have hγT : γ ^ T ≤ (1 / 2) ^ K' := by
    rw [hTK', pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hγ0 _) (gamma_pow_le_half N) K'
  set A : ℝ := r ^ 2 with hA
  have hApos : 0 < A := by positivity
  have hW : ((volRatio n : ℚ) : ℝ) = R2 / A := by
    rw [hA, hR2, hr]; simp [volRatio]
  have hWlt : R2 / A < 2 ^ L := by
    rw [← hW]
    have h1 := Nat.le_ceil (volRatio n)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌈volRatio n⌉₊
    have h3 : ((volRatio n : ℚ) : ℝ) ≤ ((⌈volRatio n⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : ((⌈volRatio n⌉₊ : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hWN : (R2 / A) ^ N < (2 : ℝ) ^ K' := by
    rw [hK, pow_mul']
    exact pow_lt_pow_left₀ hWlt (by positivity) (by omega)
  have hchain2 : A ^ N ≤ (1 / 2) ^ K' * R2 ^ N :=
    hdetlo.trans (h3.trans (mul_le_mul_of_nonneg_right hγT (by positivity)))
  have : (2 : ℝ) ^ K' ≤ (R2 / A) ^ N := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2K : (0 : ℝ) < 2 ^ K' := by positivity
    calc (2 : ℝ) ^ K' * A ^ N ≤ 2 ^ K' * ((1 / 2) ^ K' * R2 ^ N) :=
          mul_le_mul_of_nonneg_left hchain2 h2K.le
      _ = R2 ^ N := by rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

end RecGaussColoring.Main.T15.T15S

-- ===== Part4 =====

open Matrix

namespace RecGaussColoring.Main.T15.T15S

open SDPProof
open STOC2027BoolCSP.Approximation.SDPSolver (psdWitness cutUpdate slack)

theorem sdp_correct' (I : Graph3) (hn : 3 ≤ I.n) (h3 : ThreeColorable I) :
    (sdpOut I.n (adjOf (encGraph I) I.n))ᵀ = sdpOut I.n (adjOf (encGraph I) I.n) ∧
    (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ sdpOut I.n (adjOf (encGraph I) I.n) *ᵥ x) ∧
    (∀ i, sdpOut I.n (adjOf (encGraph I) I.n) i i = 1) ∧
    ∀ i j, I.G.Adj i j →
      |((sdpOut I.n (adjOf (encGraph I) I.n) i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2 := by
  set adj := adjOf (encGraph I) I.n with hadj
  obtain ⟨C⟩ := h3
  set χ : Fin I.n → Fin 3 := fun i => C i with hχdef
  have hχ : ∀ i j, edge adj i j = true → χ i ≠ χ j := by
    intro i j he
    exact C.valid ((edge_adjOf I i j).mp he)
  have hη0 : (0 : ℚ) ≤ eta I.n := by unfold eta; positivity
  have hsdp : sdpOut I.n adj = (1 / (1 + eta I.n)) • shifted adj (sdpCoords I.n adj) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsdp, transpose_smul, shifted_symm]
  · intro x
    obtain ⟨y, hy, hw⟩ := sdp_found adj hn χ hχ
    have hc : sdpCoords I.n adj = y := by
      unfold sdpCoords; rw [hy]; rfl
    rw [hsdp, hc, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hpsd := psdWitness_none I.n _ (shifted_isSymm adj y) hw (castV x)
    rw [quad_cast] at hpsd
    have : (0 : ℚ) ≤ x ⬝ᵥ shifted adj y *ᵥ x := by exact_mod_cast hpsd
    exact mul_nonneg (by positivity) this
  · intro i
    rw [hsdp]
    simp only [Matrix.smul_apply, shifted, gram, Matrix.add_apply, Matrix.one_apply_eq,
      if_true, smul_eq_mul, mul_one]
    field_simp
  · intro i j hij
    have hne : i ≠ j := I.G.ne_of_adj hij
    have he : edge adj i j = true := (edge_adjOf I i j).mpr hij
    have hval : sdpOut I.n adj i j = (1 / (1 + eta I.n)) * (-1 / 2) := by
      rw [hsdp]
      simp only [Matrix.smul_apply, shifted, gram, Matrix.add_apply, Matrix.one_apply_ne hne,
        hne, he, if_false, if_true, smul_eq_mul, mul_zero, add_zero]
    have key : |sdpOut I.n adj i j + 1 / 2| ≤ 1 / (I.n : ℚ) ^ 2 := by
      rw [hval]
      have hnpos : (0 : ℚ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
      have e : 1 / (1 + eta I.n) * (-1 / 2) + 1 / 2 = eta I.n / (2 * (1 + eta I.n)) := by
        field_simp; ring
      rw [e, abs_of_nonneg (by positivity)]
      have h1 : eta I.n / (2 * (1 + eta I.n)) ≤ eta I.n := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : eta I.n ≤ 1 / (I.n : ℚ) ^ 2 := by
        unfold eta
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
    have : ((sdpOut I.n adj i j : ℚ) : ℝ) + 1 / 2 = ((sdpOut I.n adj i j + 1 / 2 : ℚ) : ℝ) := by
      push_cast; ring
    rw [this, ← Rat.cast_abs]
    have h' : (((1 / (I.n : ℚ) ^ 2 : ℚ)) : ℝ) = 1 / (I.n : ℝ) ^ 2 := by push_cast; ring
    rw [← h']
    exact_mod_cast key

end RecGaussColoring.Main.T15.T15S


open Matrix RecGaussColoring.Main RecGaussColoring.Main.T15 in
theorem solution (I : Graph3) (hn : 3 ≤ I.n) (h3 : ThreeColorable I) :
    (sdpOut I.n (adjOf (encGraph I) I.n))ᵀ = sdpOut I.n (adjOf (encGraph I) I.n) ∧
    (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ sdpOut I.n (adjOf (encGraph I) I.n) *ᵥ x) ∧
    (∀ i, sdpOut I.n (adjOf (encGraph I) I.n) i i = 1) ∧
    ∀ i j, I.G.Adj i j →
      |((sdpOut I.n (adjOf (encGraph I) I.n) i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2 :=
  RecGaussColoring.Main.T15.T15S.sdp_correct' I hn h3
