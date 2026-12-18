-- Prove2me | solution 1 for DistMonogamy.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:16:06.693091+00:00
-- url     : https://prove2.me/submissions/d3a405c9-6577-4a5e-8250-af3274972cb5

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false

open scoped InnerProductSpace

namespace DistMonogamy
namespace L14

/-- real-valued vectors as vectors of `ℂ^n` -/
noncomputable def toE {n : ℕ} (u : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => (u i : ℂ))

lemma inner_toE {n : ℕ} (u w : Fin n → ℝ) :
    inner ℂ (toE u) (toE w) = ((∑ i, u i * w i : ℝ) : ℂ) := by
  simp [toE, PiLp.inner_apply, Complex.ofReal_sum, mul_comm]

lemma norm_sq_toE {n : ℕ} (u : Fin n → ℝ) : ‖toE u‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [toE, EuclideanSpace.norm_sq_eq]
  simp

lemma norm_toE_eq_one {n : ℕ} (u : Fin n → ℝ) (h : ∑ i, u i ^ 2 = 1) : ‖toE u‖ = 1 := by
  have h1 := norm_sq_toE u
  rw [h] at h1
  have h0 : 0 ≤ ‖toE u‖ := norm_nonneg _
  rw [← Real.sqrt_sq h0, h1, Real.sqrt_one]

lemma theta_bdd {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    BddAbove (thetaValues G μ) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro t ⟨m, v, ψ, hv, hψ, rfl⟩
  calc ∑ i, ‖inner ℂ ψ (v i)‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ (v i)
        rw [hψ, hv.1 i, one_mul] at h
        have h0 : 0 ≤ ‖inner ℂ ψ (v i)‖ := norm_nonneg _
        nlinarith
    _ = Fintype.card V := by simp

/-- the indicator of a set of coordinates -/
noncomputable def ind {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

lemma sum_ind {n : ℕ} (S : Finset (Fin n)) : ∑ i, ind S i = S.card := by
  simp [ind, Finset.sum_boole]

lemma ind_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ind S i ^ 2 = ind S i := by
  unfold ind; split_ifs <;> norm_num

lemma ind_mul_disj {n : ℕ} (S T : Finset (Fin n)) (h : Disjoint S T) (i : Fin n) :
    ind S i * ind T i = 0 := by
  unfold ind
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp h hS
    simp [hS, hT]
  · simp [hS]

theorem main (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) ≤ theta (kneser n k) μ := by
  have hn : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hchoose : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h
    have h' : ((n * (n - 1).choose (k - 1) : ℕ) : ℝ) = ((n.choose k * k : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  suffices hmem : ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) ∈
      thetaValues (kneser n k) μ from le_csSup (theta_bdd _ _) hmem
  -- the handle `ψ = β/√n`
  set ψ : EuclideanSpace ℂ (Fin n) := toE (fun _ => 1 / Real.sqrt n) with hψdef
  have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnR.le
  have hsqn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hψ : ‖ψ‖ = 1 := by
    apply norm_toE_eq_one
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      one_pow, hsqn]
    field_simp
  rcases lt_or_eq_of_le hμ1 with hμ | hμ
  · -- the vectors `(χ_S + a β)/√(k + 2ak + a²n)` of Eq. (S1.3)
    have h1μ : 0 < 1 - μ := by linarith
    set s : ℝ := Real.sqrt (k ^ 2 + n * k * μ / (1 - μ)) with hs
    have hq : 0 ≤ (n : ℝ) * k * μ / (1 - μ) := by positivity
    have hs2 : s ^ 2 = k ^ 2 + n * k * μ / (1 - μ) := Real.sq_sqrt (by positivity)
    have hsk : (k : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
    set a : ℝ := (s - k) / n with ha
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hnR.le
    have han : a * n + k = s := by
      rw [ha]
      field_simp
      ring
    set D : ℝ := k + 2 * a * k + a ^ 2 * n with hD
    have hDn : D * n = n * k * μ / (1 - μ) + k * n := by
      have h3 : D * n = (a * n + k) ^ 2 - k ^ 2 + k * n := by rw [hD]; ring
      rw [h3, han, hs2]
      ring
    have hDval : D = k / (1 - μ) := by
      have h4 : D = (n * k * μ / (1 - μ) + k * n) / n := by
        rw [← hDn]
        field_simp
      rw [h4]
      field_simp
      ring
    have hDpos : 0 < D := by rw [hDval]; positivity
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
    have hsqD0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
    let v : {S : Finset (Fin n) // S.card = k} → EuclideanSpace ℂ (Fin n) :=
      fun S => toE (fun i => (ind S.1 i + a) / Real.sqrt D)
    refine ⟨n, v, ψ, ⟨?_, ?_⟩, hψ, ?_⟩
    · -- unit vectors
      intro S
      apply norm_toE_eq_one
      have h5 : ∀ i, ((ind S.1 i + a) / Real.sqrt D) ^ 2 =
          (ind S.1 i * (1 + 2 * a) + a ^ 2) / D := by
        intro i
        rw [div_pow, hsqD, add_sq, ind_sq]
        ring
      simp only [h5]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ind, S.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_one_iff_eq hDpos.ne', hD]
      ring
    · -- overlaps of adjacent (disjoint) sets equal `μ`
      intro S T hST
      have hdisj : Disjoint S.1 T.1 := by
        rw [kneser, SimpleGraph.fromRel_adj] at hST
        rcases hST.2 with h | h
        · exact h
        · exact h.symm
      rw [inner_toE, Complex.norm_real, Real.norm_eq_abs]
      have h6 : ∑ i, (ind S.1 i + a) / Real.sqrt D * ((ind T.1 i + a) / Real.sqrt D) =
          (∑ i, ind S.1 i * ind T.1 i + a * ∑ i, ind S.1 i + a * ∑ i, ind T.1 i + n * a ^ 2) / D := by
        rw [eq_div_iff hDpos.ne']
        have h7 : ∀ i, (ind S.1 i + a) / Real.sqrt D * ((ind T.1 i + a) / Real.sqrt D) * D =
            ind S.1 i * ind T.1 i + a * ind S.1 i + a * ind T.1 i + a ^ 2 := by
          intro i
          rw [div_mul_div_comm, ← sq, hsqD]
          field_simp
          ring
        rw [Finset.sum_mul]
        simp only [h7, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h6]
      simp only [ind_mul_disj S.1 T.1 hdisj, Finset.sum_const_zero, sum_ind, S.2, T.2]
      have h8 : (0 + a * k + a * k + n * a ^ 2) / D = μ := by
        rw [div_eq_iff hDpos.ne', hDval]
        have h9 : a * k + a * k + n * a ^ 2 = D - k := by rw [hD]; ring
        rw [zero_add, h9, hDval]
        field_simp
        ring
      rw [h8, abs_of_nonneg hμ0]
    · -- the value of the objective
      have h10 : ∀ S : {S : Finset (Fin n) // S.card = k}, ‖inner ℂ ψ (v S)‖ ^ 2 =
          (k + a * n) ^ 2 / (n * D) := by
        intro S
        rw [hψdef, inner_toE, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h11 : ∑ i, 1 / Real.sqrt n * ((ind S.1 i + a) / Real.sqrt D) =
            (k + a * n) / (Real.sqrt n * Real.sqrt D) := by
          have h12 : ∀ i, 1 / Real.sqrt n * ((ind S.1 i + a) / Real.sqrt D) =
              (ind S.1 i + a) / (Real.sqrt n * Real.sqrt D) := by
            intro i
            field_simp
          simp only [h12]
          rw [← Finset.sum_div, Finset.sum_add_distrib, sum_ind, S.2]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [h11, div_pow, mul_pow, hsqn, hsqD]
      simp only [h10, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      have hc' : ((n - 1).choose (k - 1) : ℝ) = k * (n.choose k : ℝ) / n := by
        rw [eq_div_iff hnR.ne', mul_comm, hchoose]
      have han' : (k : ℝ) + a * n = s := by linarith
      rw [hc', han', hs2, hDval]
      field_simp
      ring
  · -- `μ = 1`: all vectors equal to the handle
    subst hμ
    refine ⟨n, fun _ => ψ, ψ, ⟨fun _ => hψ, ?_⟩, hψ, ?_⟩
    · intro S T _
      have h := norm_inner_le_norm (𝕜 := ℂ) ψ ψ
      rw [hψ, one_mul] at h
      exact h
    · have h13 : ‖inner ℂ ψ ψ‖ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ]
        simp
      simp only [h13, one_pow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
      have hc' : ((n - 1).choose (k - 1) : ℝ) = k * (n.choose k : ℝ) / n := by
        rw [eq_div_iff hnR.ne', mul_comm, hchoose]
      rw [hc']
      field_simp
      ring

end L14
end DistMonogamy

open DistMonogamy

theorem solution (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) ≤ theta (kneser n k) μ :=
  L14.main n k hk hkn μ hμ0 hμ1
