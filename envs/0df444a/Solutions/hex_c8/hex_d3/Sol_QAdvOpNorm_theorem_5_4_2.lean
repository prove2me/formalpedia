-- Prove2me | solution 2 for QAdvOpNorm.theorem_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:38:31.910648+00:00
-- url     : https://prove2.me/submissions/f9fe02d4-1459-49f6-a24d-33d75d349c1a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games
import Theorems.hex_2f.hex_84.Thm_QAdvOpNorm_theorem_4_5
import Theorems.hex_7e.hex_c4.Thm_QAdvOpNorm_lemma_5_2

set_option autoImplicit false

open Matrix QAdvOpNorm

namespace GW

lemma omega_star (m k k' : ℕ) (h : m ∣ k + k') : star (omega m k) = omega m k' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [omega]
  obtain ⟨c, hc⟩ := h
  have hk' : (k' : ℂ) = m * c - k := by
    have : ((k + k' : ℕ) : ℂ) = ((m * c : ℕ) : ℂ) := by rw [hc]
    push_cast at this; linear_combination this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold omega
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, hk']
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑m * ↑c - ↑k) / ↑m =
      (c : ℂ) * (2 * Real.pi * Complex.I) + (-(2 * Real.pi * Complex.I * k / m)) by
    field_simp; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring


lemma omega_add' (m a b : ℕ) : omega m (a + b) = omega m a * omega m b := by
  unfold omega; push_cast; rw [← Complex.exp_add]; congr 1; ring

lemma omega_zero' (m : ℕ) : omega m 0 = 1 := by simp [omega]

lemma omega_sum' {ι : Type} (m : ℕ) (s : Finset ι) (a : ι → ℕ) :
    omega m (∑ i ∈ s, a i) = ∏ i ∈ s, omega m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, omega_add', ih]

/-- orthogonality of characters: `Σ_u ω_N^{u k} = 0` unless `N ∣ k` -/
lemma omega_geom_sum (N k : ℕ) (hN : 0 < N) (hk : ¬ N ∣ k) :
    ∑ u : Fin N, omega N ((u : ℕ) * k) = 0 := by
  set ζ := omega N k
  have hpow : ∀ u : ℕ, omega N (u * k) = ζ ^ u := by
    intro u; unfold ζ omega; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow]; unfold omega
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N * k : ℕ) : ℂ) / (N : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hζ1 : ζ ≠ 1 := by
    intro h
    unfold ζ omega at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (k : ℂ) = n * N := by
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (2 * Real.pi * Complex.I) * (n * N) := by
        rw [div_eq_iff hN'] at hn; rw [hn]; ring
      exact mul_left_cancel₀ hpi h'
    have h3 : (k : ℤ) = n * N := by exact_mod_cast h2
    apply hk
    have : (N : ℤ) ∣ (k : ℤ) := ⟨n, by rw [h3]; ring⟩
    exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (fun u => omega N (u * k)) N]
  simp only [hpow]
  rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]


lemma omega_mul_self (m u : ℕ) (hm : 0 < m) : omega m (u * m) = 1 := by
  unfold omega
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((u * m : ℕ) : ℂ) / (m : ℂ) =
    (u : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_nat_mul_two_pi_mul_I u

lemma dftInv_orth (m : ℕ) (hm : 0 < m) (v v' : Fin m) :
    ∑ u : Fin m, dftInv m v u * star (dftInv m v' u) = if v = v' then 1 else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * ((Real.sqrt (m : ℝ))⁻¹ : ℂ) = 1 / (m : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have hstar : star (((Real.sqrt (m : ℝ))⁻¹ : ℂ)) = ((Real.sqrt (m : ℝ))⁻¹ : ℂ) := by
    simp [Complex.conj_ofReal]
  have e : ∀ u : Fin m, dftInv m v u * star (dftInv m v' u) =
      (1 / (m : ℂ)) * omega m ((u : ℕ) * (m - (v : ℕ) + (v' : ℕ))) := by
    intro u
    unfold dftInv
    rw [star_mul', star_star, hstar]
    have h1 : star (omega m ((u : ℕ) * (v : ℕ))) = omega m ((u : ℕ) * (m - (v : ℕ))) := by
      apply omega_star
      refine ⟨u, ?_⟩
      have := v.2
      rw [← Nat.mul_add, Nat.add_sub_cancel' this.le, mul_comm]
    rw [h1, show (u : ℕ) * (m - (v : ℕ) + (v' : ℕ)) = (u : ℕ) * (m - (v : ℕ)) + (u : ℕ) * v' by ring,
      omega_add']
    rw [← hs]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  by_cases hvv : v = v'
  · subst hvv
    rw [if_pos rfl]
    have : ∀ u : Fin m, omega m ((u : ℕ) * (m - (v : ℕ) + (v : ℕ))) = 1 := by
      intro u
      rw [Nat.sub_add_cancel v.2.le]
      exact omega_mul_self m u hm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hvv]
    have hk : ¬ m ∣ (m - (v : ℕ) + (v' : ℕ)) := by
      intro hd
      have h1 := v.2; have h2 := v'.2
      have hne : (v : ℕ) ≠ (v' : ℕ) := fun h => hvv (Fin.ext h)
      obtain ⟨c, hc⟩ := hd
      have h3 : m - (v : ℕ) + (v' : ℕ) < 2 * m := by omega
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
    rw [show (∑ u : Fin m, omega m ((u : ℕ) * (m - (v : ℕ) + (v' : ℕ)))) = 0 from
      omega_geom_sum m _ hm hk, mul_zero]

lemma dftInv_mul_star (m : ℕ) (hm : 0 < m) : dftInv m * star (dftInv m) = 1 := by
  ext v v'
  rw [mul_apply, one_apply]
  simp only [star_apply]
  exact dftInv_orth m hm v v'

lemma blockB_unitary {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (B : Matrix β β ℂ) (hB : B * star B = 1)
    (M : Matrix ((α × β) × γ) ((α × β) × γ) ℂ)
    (hM : ∀ r c, M r c = if r.1.1 = c.1.1 ∧ r.2 = c.2 then B r.1.2 c.1.2 else 0) :
    M ∈ unitaryGroup ((α × β) × γ) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext r c
  rw [mul_apply, one_apply]
  simp only [star_apply, hM]
  have hBe := congrFun (congrFun hB r.1.2) c.1.2
  rw [mul_apply, one_apply] at hBe
  simp only [star_apply] at hBe
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r.1.1]
  · rw [Finset.sum_comm, Finset.sum_eq_single r.2]
    · by_cases h : r.1.1 = c.1.1 ∧ r.2 = c.2
      · simp only [true_and, h, and_self, if_true]
        rw [hBe]
        obtain ⟨⟨r1, r2⟩, r3⟩ := r
        obtain ⟨⟨c1, c2⟩, c3⟩ := c
        simp only at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        simp
      · have : r ≠ c := fun h' => h ⟨by rw [h'], by rw [h']⟩
        rw [if_neg this]
        apply Finset.sum_eq_zero; intro b _
        by_cases h1 : c.1.1 = r.1.1 ∧ c.2 = r.2
        · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h
        · simp [h1]
    · intro g _ hg; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hg]
    · simp
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro g _
    simp [Ne.symm ha]
  · simp

lemma diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, d i * star (d i) = 1) : diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, one_apply, Pi.star_apply]
  split_ifs with h
  · subst h; exact hd i
  · rfl

lemma unifAmp_normSq (ι : Type) [Fintype ι] :
    Complex.normSq (unifAmp ι) = 1 / (Fintype.card ι : ℝ) := by
  unfold unifAmp
  rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

lemma omega_mul_star (m k : ℕ) (hm : 0 < m) : omega m k * star (omega m k) = 1 := by
  have hkm : k + k * (m - 1) = k * m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [omega_star m k (k * (m - 1)) ⟨k, by rw [hkm, mul_comm]⟩, ← omega_add', hkm]
  exact omega_mul_self m k hm

lemma blockB2_unitary {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (B : Matrix β β ℂ) (hB : B * star B = 1)
    (M : Matrix (α × (β × γ)) (α × (β × γ)) ℂ)
    (hM : ∀ r c, M r c = if r.1 = c.1 ∧ r.2.2 = c.2.2 then B r.2.1 c.2.1 else 0) :
    M ∈ unitaryGroup (α × (β × γ)) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext r c
  rw [mul_apply, one_apply]
  simp only [star_apply, hM]
  have hBe := congrFun (congrFun hB r.2.1) c.2.1
  rw [mul_apply, one_apply] at hBe
  simp only [star_apply] at hBe
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r.1]
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r.2.2]
    · by_cases h : r.1 = c.1 ∧ r.2.2 = c.2.2
      · simp only [true_and, h, and_self, if_true]
        rw [hBe]
        obtain ⟨r1, r2, r3⟩ := r
        obtain ⟨c1, c2, c3⟩ := c
        simp only at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        simp
      · have : r ≠ c := fun h' => h ⟨by rw [h'], by rw [h']⟩
        rw [if_neg this]
        apply Finset.sum_eq_zero; intro b _
        by_cases h1 : c.1 = r.1 ∧ c.2.2 = r.2.2
        · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h
        · simp [h1]
    · intro g _ hg; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hg]
    · simp
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _
    simp [Ne.symm ha]
  · simp

lemma prg_init (N M : ℕ) (hN : 0 < N) (hM : 0 < M) :
    ∑ r : (Fin 2 × Fin N × Fin M) × (Fin M × Fin 2 × (Fin N × Fin M)),
      Complex.normSq (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
        (if r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) = 1 := by
  rw [Fintype.sum_prod_type]
  have inner : ∑ y : Fin M × Fin 2 × (Fin N × Fin M),
      Complex.normSq (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
        (if y.2.1 = 0 ∧ y.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) =
      (M : ℝ) * (1 / ((2 * N * M : ℕ) : ℝ) * (1 / M)) := by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ y1 : Fin M, ∑ y2 : Fin 2 × (Fin N × Fin M),
        Complex.normSq (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
          (if (y1, y2).2.1 = 0 ∧ (y1, y2).2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) =
        1 / ((2 * N * M : ℕ) : ℝ) * (1 / M) := by
      intro y1
      rw [Finset.sum_eq_single (0, (⟨0, hN⟩, ⟨0, hM⟩))]
      · simp only [and_self, if_true, mul_one, map_mul, unifAmp_normSq, Fintype.card_prod,
          Fintype.card_fin]
        push_cast; ring
      · intro y _ hy
        have : ¬ ((y1, y).2.1 = 0 ∧ (y1, y).2.2 = (⟨0, hN⟩, ⟨0, hM⟩)) := by
          rintro ⟨h1, h2⟩; apply hy
          obtain ⟨y2, y3⟩ := y; simp only at h1 h2; rw [h1, h2]
        rw [if_neg this, mul_zero, map_zero]
      · simp
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast; field_simp

lemma prg_WF (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : (prg N M hN hM).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsUnitVec
    exact prg_init N M hN hM
  · intro i _
    unfold IsUnitaryMat
    by_cases hi : i = 0
    · have e : (prg N M hN hM).sample.U i = Matrix.diagonal fun r :
          (Fin 2 × Fin N × Fin M) × (Fin M × Fin 2 × (Fin N × Fin M)) =>
          if r.1.1 = 1 then omega M ((r.2.1 : ℕ) * (r.1.2.2 : ℕ)) else 1 := by
        subst hi; simp [prg]
      rw [e]
      apply diag_unitary
      intro r
      split_ifs
      · exact omega_mul_star M _ hM
      · simp
    · exact blockB2_unitary (dftInv M) (dftInv_mul_star M hM) _
        (fun r c => by simp [prg, hi]; rfl)
  · intro i _
    exact one_mem _
  · intro i _
    exact one_mem _

end GW

/-- Theorem 5.4 (arXiv:2609.37467v1, p. 25). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (K N M : ℕ) (hK : 0 < K) (hN : 0 < N) (hM : 0 < M) (S T : ℕ),
      advQAI (saltedGame (prg N M hN hM) K hK) S T ≤
        C * (Real.sqrt ((S * (T + 1) : ℝ) / (K * N)) + (T : ℝ) ^ 2 / N) := by
  refine ⟨2 * Real.sqrt 2, by positivity, ?_⟩
  intro K N M hK hN hM S T
  have hG := GW.prg_WF N M hN hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : IsDiffuse (BaseModel.qrom N M hN hM) (prg N M hN hM) T (1 / 2) N
      (2 * (T : ℝ) ^ 2 / N) 1 := by
    refine ⟨by norm_num, by norm_num, hNr, by positivity, one_pos, ?_⟩
    intro A _ _ alg halg Aux _ _ ψ hψ
    have h := (lemma_5_2 N M hN hM T A alg halg).1 Aux ψ hψ
    rw [one_mul, ← Real.sqrt_eq_rpow]
    exact (h.trans (min_le_right _ _)).trans_eq (add_comm _ _)
  have h1 : advQAI (saltedGame (prg N M hN hM) K hK) S T ≤
      Real.sqrt 2 * (2 * (T : ℝ) ^ 2 / N +
        1 * ((S : ℝ) * ((2 * (1 + T + 0) : ℕ) : ℝ) / (K * N)) ^ (1 / 2 : ℝ)) :=
    theorem_4_5 (BaseModel.qrom N M hN hM) (prg N M hN hM) hG T (1 / 2) N
      (2 * (T : ℝ) ^ 2 / N) 1 hD S K hK
  have hr : ((S : ℝ) * ((2 * (1 + T + 0) : ℕ) : ℝ) / (K * N)) =
      2 * ((S * (T + 1) : ℝ) / (K * N)) := by
    push_cast; ring
  rw [hr, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)] at h1
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hT : 0 ≤ (T : ℝ) ^ 2 / N := by positivity
  have hq : 0 ≤ Real.sqrt ((S * (T + 1) : ℝ) / (K * N)) := Real.sqrt_nonneg _
  calc _ ≤ _ := h1
    _ = 2 * Real.sqrt ((S * (T + 1) : ℝ) / (K * N)) + 2 * Real.sqrt 2 * ((T : ℝ) ^ 2 / N) := by
        rw [mul_add, ← mul_assoc, hs2]; ring
    _ ≤ 2 * Real.sqrt 2 * (Real.sqrt ((S * (T + 1) : ℝ) / (K * N)) + (T : ℝ) ^ 2 / N) := by
        nlinarith
