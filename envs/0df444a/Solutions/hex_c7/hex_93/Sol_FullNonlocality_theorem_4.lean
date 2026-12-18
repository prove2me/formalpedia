-- Prove2me | solution 1 for FullNonlocality.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:06.090479+00:00
-- url     : https://prove2.me/submissions/4dbb0661-e5d1-45f3-8ebe-7fb3e45b61f4

import Mathlib
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

open Matrix

open FullNonlocality

/-- The overlap of the Schmidt vector with a product vector `a ⊗ b`. -/
private lemma schmidt_inner {d : ℕ} (lam : Fin d → ℝ) (a b : Fin d → ℂ) :
    star (schmidtVec lam) ⬝ᵥ (fun ij : Fin d × Fin d => a ij.1 * b ij.2) =
      ∑ i, (Real.sqrt (lam i) : ℂ) * (a i * b i) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [schmidtVec]
  · intro j _ hji
    simp [schmidtVec, Ne.symm hji]
  · simp

/-- Diagonal entries of the completeness relation `∑_l |u_l⟩⟨u_l| = 1`. -/
private lemma diag_sum {d k : ℕ} (u : Fin k → Fin d → ℂ)
    (hu : ∑ l, vecMulVec (u l) (star (u l)) = 1) (i : Fin d) :
    ∑ l, ‖u l i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hu i) i
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.one_apply_eq] at h
  have hc : ∀ l, u l i * star (u l i) = ((‖u l i‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hc] at h
  exact_mod_cast h

/-- Every element of a rank-one POVM has norm at most one: `⟨u_l|u_l⟩ ≤ 1`. -/
private lemma norm_sq_le_one {d k : ℕ} (u : Fin k → Fin d → ℂ)
    (hu : ∑ l, vecMulVec (u l) (star (u l)) = 1) (l : Fin k) :
    ∑ i, ‖u l i‖ ^ 2 ≤ 1 := by
  set N : ℝ := ∑ i, ‖u l i‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  -- `c l' = ⟨u_l | u_l'⟩`
  set c : Fin k → ℂ := fun l' => ∑ i, star (u l i) * u l' i with hc
  have hcl : c l = (N : ℂ) := by
    simp only [hc, hN]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  -- `∑_{l'} |c l'|² = ⟨u_l| (∑_{l'} |u_l'⟩⟨u_l'|) |u_l⟩ = ⟨u_l|u_l⟩`
  have hsum : ∑ l', c l' * star (c l') = (N : ℂ) := by
    have e1 : ∀ l', c l' * star (c l') =
        ∑ i, ∑ j, star (u l i) * (u l' i * star (u l' j)) * u l j := by
      intro l'
      simp only [hc, star_sum, star_mul', star_star]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i, ∑ l', ∑ j, star (u l i) * (u l' i * star (u l' j)) * u l j =
        ∑ j, star (u l i) * (∑ l', vecMulVec (u l') (star (u l'))) i j * u l j := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    simp only [e2, hu]
    rw [← hcl]
    simp only [hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hsumR : ∑ l', Complex.normSq (c l') = N := by
    have : ∀ l', c l' * star (c l') = ((Complex.normSq (c l') : ℝ) : ℂ) := by
      intro l'
      rw [Complex.star_def, Complex.mul_conj]
    simp only [this] at hsum
    exact_mod_cast hsum
  have hle : Complex.normSq (c l) ≤ ∑ l', Complex.normSq (c l') :=
    Finset.single_le_sum (f := fun l' => Complex.normSq (c l'))
      (fun l' _ => Complex.normSq_nonneg _) (Finset.mem_univ l)
  rw [hcl, Complex.normSq_ofReal, hsumR] at hle
  nlinarith

/-- The elementary inequality behind (G1). -/
private lemma final_ineq (l0 l1 s t mA mB : ℝ)
    (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (hs : 1 / mA ≤ s) (ht : 1 / mB ≤ t)
    (hs1 : s ≤ 1) (ht1 : t ≤ 1) :
    (Real.sqrt l0 - Real.sqrt l1 * Real.sqrt ((mA - 1) * (mB - 1))) / Real.sqrt (mA * mB) ≤
      Real.sqrt l0 * (Real.sqrt s * Real.sqrt t) -
        Real.sqrt l1 * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) := by
  have hP : 0 < Real.sqrt (mA * mB) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hP]
  have hsm : 1 ≤ s * mA := by
    rw [div_le_iff₀ (by linarith)] at hs; linarith
  have htm : 1 ≤ t * mB := by
    rw [div_le_iff₀ (by linarith)] at ht; linarith
  have hs0 : 0 ≤ s := by
    have : 0 < 1 / mA := by positivity
    linarith
  have ht0 : 0 ≤ t := by
    have : 0 < 1 / mB := by positivity
    linarith
  have h1 : 1 ≤ Real.sqrt s * Real.sqrt t * Real.sqrt (mA * mB) := by
    rw [← Real.sqrt_mul hs0, ← Real.sqrt_mul (by positivity), Real.one_le_sqrt]
    nlinarith
  have h2 : Real.sqrt (1 - s) * Real.sqrt (1 - t) * Real.sqrt (mA * mB) ≤
      Real.sqrt ((mA - 1) * (mB - 1)) := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by nlinarith)]
    apply Real.sqrt_le_sqrt
    have ha : (1 - s) * mA ≤ mA - 1 := by nlinarith
    have hb : (1 - t) * mB ≤ mB - 1 := by nlinarith
    have hb0 : 0 ≤ (1 - t) * mB := by nlinarith
    calc (1 - s) * (1 - t) * (mA * mB) = ((1 - s) * mA) * ((1 - t) * mB) := by ring
      _ ≤ (mA - 1) * (mB - 1) := mul_le_mul ha hb hb0 (by linarith)
  have hsl0 := Real.sqrt_nonneg l0
  have hsl1 := Real.sqrt_nonneg l1
  have k1 := mul_le_mul_of_nonneg_left h1 hsl0
  have k2 := mul_le_mul_of_nonneg_left h2 hsl1
  nlinarith

/-- Theorem 4 (arXiv:2604.26605v1, Eq. (33), p. 7; restated and proved in App. G, p. 15): let
`|ψ⟩ = ∑_{i<d} √λ_i |ii⟩` be entangled with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{d−1}`. If Alice and Bob perform
rank-1 measurements `{|u_l⟩⟨u_l|}_{l<kA}` and `{|v_l⟩⟨v_l|}_{l<kB}` with at most `mA`, resp. `mB`
outcomes, then some elements `A = |u_l⟩⟨u_l|`, `B = |v_{l'}⟩⟨v_{l'}|` satisfy
`|⟨ψ|A ⊗ B⟩| ≥ (√λ_0 − √λ_1 √((mA − 1)(mB − 1)))/√(mA mB)`. -/
theorem solution (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hanti : Antitone lam) (hent : 0 < lam ⟨1, by omega⟩)
    (mA mB kA kB : ℕ) (hkA : kA ≤ mA) (hkB : kB ≤ mB)
    (u : Fin kA → Fin d → ℂ) (v : Fin kB → Fin d → ℂ)
    (hu0 : ∀ l, u l ≠ 0) (hv0 : ∀ l, v l ≠ 0)
    (hu : ∑ l, vecMulVec (u l) (star (u l)) = 1) (hv : ∑ l, vecMulVec (v l) (star (v l)) = 1) :
    ∃ l l', (Real.sqrt (lam ⟨0, by omega⟩) -
          Real.sqrt (lam ⟨1, by omega⟩) * Real.sqrt (((mA : ℝ) - 1) * ((mB : ℝ) - 1))) /
        Real.sqrt ((mA : ℝ) * mB) ≤
      ‖star (schmidtVec lam) ⬝ᵥ (fun ij : Fin d × Fin d => u l ij.1 * v l' ij.2)‖ := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  -- both measurements have at least one outcome
  have hk1 : ∀ {k : ℕ} (w : Fin k → Fin d → ℂ),
      ∑ l, vecMulVec (w l) (star (w l)) = 1 → 1 ≤ k := by
    intro k w hw
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have := congrFun (congrFun hw i0) i0
      simp at this
    · exact h
  have hkA1 := hk1 u hu
  have hkB1 := hk1 v hv
  -- the element with the largest weight on `|0⟩`
  have hbig : ∀ {k m : ℕ} (w : Fin k → Fin d → ℂ), k ≤ m →
      ∑ l, vecMulVec (w l) (star (w l)) = 1 →
      ∃ l, 1 / (m : ℝ) ≤ ‖w l i0‖ ^ 2 := by
    intro k m w hkm hw
    have hk := hk1 w hw
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => ‖w l i0‖ ^ 2)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    refine ⟨l, ?_⟩
    have hsum := diag_sum w hw i0
    have hle : ∑ l', ‖w l' i0‖ ^ 2 ≤ (k : ℝ) * ‖w l i0‖ ^ 2 := by
      calc ∑ l', ‖w l' i0‖ ^ 2 ≤ ∑ _l' : Fin k, ‖w l i0‖ ^ 2 :=
            Finset.sum_le_sum fun x hx => hl x hx
        _ = (k : ℝ) * ‖w l i0‖ ^ 2 := by simp
    rw [hsum] at hle
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ‖w l i0‖]
  obtain ⟨l, hl⟩ := hbig u hkA hu
  obtain ⟨l', hl'⟩ := hbig v hkB hv
  refine ⟨l, l', ?_⟩
  rw [schmidt_inner]
  set a : Fin d → ℂ := u l with ha
  set b : Fin d → ℂ := v l' with hb
  set s : ℝ := ‖a i0‖ ^ 2 with hs
  set t : ℝ := ‖b i0‖ ^ 2 with ht
  have hna := norm_sq_le_one u hu l
  have hnb := norm_sq_le_one v hv l'
  -- tail sums
  have hsplit_a := Finset.add_sum_erase Finset.univ (fun i => ‖a i‖ ^ 2) (Finset.mem_univ i0)
  have hsplit_b := Finset.add_sum_erase Finset.univ (fun i => ‖b i‖ ^ 2) (Finset.mem_univ i0)
  have htail_a : ∑ i ∈ Finset.univ.erase i0, ‖a i‖ ^ 2 ≤ 1 - s := by
    rw [hs]; linarith
  have htail_b : ∑ i ∈ Finset.univ.erase i0, ‖b i‖ ^ 2 ≤ 1 - t := by
    rw [ht]; linarith
  have hs1 : s ≤ 1 := by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase i0, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    rw [hs]; linarith
  have ht1 : t ≤ 1 := by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase i0, ‖b i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    rw [ht]; linarith
  -- the tail of the overlap
  have hlam_le : ∀ i ∈ Finset.univ.erase i0, lam i ≤ lam i1 := by
    intro i hi
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    apply hanti
    rw [Fin.le_def]
    have : i.val ≠ 0 := fun h => hne (Fin.ext h)
    simp only [hi1]
    omega
  have htail : ‖∑ i ∈ Finset.univ.erase i0, (Real.sqrt (lam i) : ℂ) * (a i * b i)‖ ≤
      Real.sqrt (lam i1) * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) := by
    calc ‖∑ i ∈ Finset.univ.erase i0, (Real.sqrt (lam i) : ℂ) * (a i * b i)‖
        ≤ ∑ i ∈ Finset.univ.erase i0, ‖(Real.sqrt (lam i) : ℂ) * (a i * b i)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.univ.erase i0, Real.sqrt (lam i) * (‖a i‖ * ‖b i‖) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ i ∈ Finset.univ.erase i0, Real.sqrt (lam i1) * (‖a i‖ * ‖b i‖) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlam_le i hi)) (by positivity)
      _ = Real.sqrt (lam i1) * ∑ i ∈ Finset.univ.erase i0, ‖a i‖ * ‖b i‖ := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (lam i1) * (Real.sqrt (∑ i ∈ Finset.univ.erase i0, ‖a i‖ ^ 2) *
            Real.sqrt (∑ i ∈ Finset.univ.erase i0, ‖b i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (lam i1) * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul (Real.sqrt_le_sqrt htail_a) (Real.sqrt_le_sqrt htail_b)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hhead : ‖(Real.sqrt (lam i0) : ℂ) * (a i0 * b i0)‖ =
      Real.sqrt (lam i0) * (Real.sqrt s * Real.sqrt t) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hs, ht, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hmA : (1 : ℝ) ≤ mA := by exact_mod_cast hkA1.trans hkA
  have hmB : (1 : ℝ) ≤ mB := by exact_mod_cast hkB1.trans hkB
  have hfin := final_ineq (lam i0) (lam i1) s t mA mB hmA hmB hl hl'
    hs1 ht1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  set H := (Real.sqrt (lam i0) : ℂ) * (a i0 * b i0) with hH
  set T := ∑ i ∈ Finset.univ.erase i0, (Real.sqrt (lam i) : ℂ) * (a i * b i) with hT
  have htri : ‖H‖ - ‖T‖ ≤ ‖H + T‖ := by
    have := norm_sub_le (H + T) T
    simp only [add_sub_cancel_right] at this
    linarith
  linarith
