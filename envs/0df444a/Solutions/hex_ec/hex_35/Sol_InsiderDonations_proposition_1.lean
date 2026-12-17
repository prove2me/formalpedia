-- Prove2me | solution 1 for InsiderDonations.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:20:00.808125+00:00
-- url     : https://prove2.me/submissions/f52b5fae-3b1a-4176-82b9-6b8edcb5c31a

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model
import Theorems.hex_bb.hex_d4.Thm_InsiderDonations_eq_A3
import Theorems.hex_9e.hex_dd.Thm_InsiderDonations_eq_A4

open MeasureTheory ProbabilityTheory

section Prop1Helpers

open InsiderDonations

private lemma lawU_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (lawU P) := by
  unfold lawU; infer_instance

private lemma lawψ_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (lawψ P) := by
  unfold lawψ; infer_instance

private lemma noiseLaw_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw
  have := lawU_isProb P
  have := lawψ_isProb P
  infer_instance

/-- Basic positivity facts implied by `P.Standing` and `0 < P.τo`. -/
private lemma standing_facts {m n : ℕ} (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo) :
    (0 : ℝ) < m ∧ 0 < P.N ∧ 0 < P.B ∧ 0 < P.A ∧
    0 < 4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 ∧
    0 < lamStar P ∧ P.A + P.B = P.N * P.τo := by
  rcases hP with ⟨hm1, _, _, _, hσv, hσu, _, _, _, hτc_le, hτo_lt, hint⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN : 0 < P.N := by unfold Params.N; positivity
  have h1mτc : 0 < 1 - P.τc := by linarith
  have hB : 0 < P.B := by
    unfold Params.B
    have : 0 ≤ (n : ℝ) * P.τo := by positivity
    nlinarith
  have hmN2 : 0 < (m : ℝ) * P.N ^ 2 := by positivity
  have hrad_div : 0 < 4 * P.σv ^ 2 * P.A * P.B / (m * P.N ^ 2) :=
    lt_of_le_of_lt (sq_nonneg P.σψ) hint
  have h4AB : 0 < 4 * P.σv ^ 2 * P.A * P.B := by
    have := mul_pos hrad_div hmN2
    rwa [div_mul_cancel₀ _ hmN2.ne'] at this
  have hA : 0 < P.A := by
    by_contra hA_le
    push Not at hA_le
    have : 4 * P.σv ^ 2 * P.A * P.B ≤ 0 := by
      have h1 : 0 ≤ 4 * P.σv ^ 2 := by positivity
      have h2 : 4 * P.σv ^ 2 * P.A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hA_le
      exact mul_nonpos_of_nonpos_of_nonneg h2 hB.le
    linarith
  have hrad : 0 < 4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
    have hlt := (lt_div_iff₀ hmN2).mp hint
    linarith
  have hlamStar : 0 < lamStar P := by
    unfold lamStar
    exact div_pos (Real.sqrt_pos.mpr hrad) (by positivity)
  have hA_add_B : P.A + P.B = P.N * P.τo := by
    unfold Params.A Params.B Params.N; ring
  exact ⟨hm, hN, hB, hA, hrad, hlamStar, hA_add_B⟩

/-- Under `DonorOptimal P s`, the price sensitivity `s.lam` must be strictly positive. -/
private lemma lam_pos_of_donorOptimal {m n : ℕ} (P : Params m n) (hP : P.Standing)
    (hτo : 0 < P.τo) (s : Profile m n) (hd : DonorOptimal P s) : 0 < s.lam := by
  have := lawU_isProb P
  have := lawψ_isProb P
  have := noiseLaw_isProb P
  rcases hP with ⟨hm1, _, _, _, _, _, _, hω, _, _, _, _⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let R : ℝ × (Fin m → ℝ) → ℝ := fun z =>
    z.1 + ∑ k ∈ Finset.univ.erase i₀, P.omega * donate s k 0 (z.2 k) + ∑ j, trade s j 0
  have hR_int : Integrable R (noiseLaw P) := by
    have hu : Integrable (fun z : ℝ × (Fin m → ℝ) => z.1) (noiseLaw P) :=
      ((memLp_id_gaussianReal (μ := 0) (v := (P.σu ^ 2).toNNReal) 1).integrable le_rfl).comp_fst _
    have hsum : Integrable (fun z : ℝ × (Fin m → ℝ) =>
        ∑ k ∈ Finset.univ.erase i₀, P.omega * donate s k 0 (z.2 k)) (noiseLaw P) := by
      refine integrable_finsetSum _ fun k _ => ?_
      have hψk : Integrable (fun ψ : Fin m → ℝ => ψ k) (Measure.pi fun _ : Fin m => lawψ P) := by
        have h1 : Integrable (fun x : ℝ => x) (lawψ P) :=
          (memLp_id_gaussianReal (μ := P.ψbar) (v := (P.σψ ^ 2).toNNReal) 1).integrable le_rfl
        have hmp := measurePreserving_eval (fun _ : Fin m => lawψ P) k
        exact (hmp.integrable_comp_of_integrable h1)
      have hψk' : Integrable (fun z : ℝ × (Fin m → ℝ) => z.2 k) (noiseLaw P) :=
        hψk.comp_snd _
      have hdon : Integrable (fun z : ℝ × (Fin m → ℝ) => donate s k 0 (z.2 k)) (noiseLaw P) := by
        simp only [donate, mul_zero, add_zero]
        exact (integrable_const (s.dConst k)).add (hψk'.const_mul (s.dTaste k))
      exact hdon.const_mul P.omega
    exact (hu.add hsum).add (integrable_const _)
  let K : ℝ := ∫ z, R z ∂(noiseLaw P)
  let a : ℝ := -s.lam * P.omega * P.τo
  let b : ℝ → ℝ := fun ψ₀ => s.α * P.τo - s.lam * P.τo * K + ψ₀
  let c₀ : ℝ := P.I i₀ * (1 - P.τo)
  have hpay : ∀ ψ₀ d : ℝ, donorPayoff P s i₀ 0 ψ₀ d = a * d ^ 2 + b ψ₀ * d + c₀ := by
    intro ψ₀ d
    unfold donorPayoff price
    have hrew : (fun z : ℝ × (Fin m → ℝ) =>
        (P.H i₀ - d) * (1 - P.τc) * 0 + P.I i₀ -
        (P.I i₀ - (s.α - s.lam * (z.1 + P.omega * d +
          ∑ k ∈ Finset.univ.erase i₀, P.omega * donate s k 0 (z.2 k) +
          ∑ j, trade s j 0)) * d) * P.τo + ψ₀ * d) =
        fun z => (a * d ^ 2 + (s.α * P.τo + ψ₀) * d + c₀) + (-s.lam * P.τo * d) * R z := by
      ext z
      simp only [a, c₀, R]
      ring
    rw [hrew, integral_add (integrable_const _) (hR_int.const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_const_mul]
    simp only [K, b]
    ring
  have hmax : ∀ ψ₀ d : ℝ, a * d ^ 2 + b ψ₀ * d + c₀ ≤
      a * (donate s i₀ 0 ψ₀) ^ 2 + b ψ₀ * (donate s i₀ 0 ψ₀) + c₀ := by
    intro ψ₀ d
    rw [← hpay, ← hpay]
    exact hd i₀ 0 ψ₀ d
  -- Second-difference test at `ψ₀ = 0` yields `2 * a ≤ 0`, so `0 ≤ s.lam`
  have ha_le : a ≤ 0 := by
    let d₀ := donate s i₀ 0 0
    have h1 := hmax 0 (d₀ + 1)
    have h2 := hmax 0 (d₀ - 1)
    nlinarith
  have hlam_nonneg : 0 ≤ s.lam := by
    by_contra hlt
    push Not at hlt
    have : 0 < a := by
      dsimp only [a]
      have : 0 < -s.lam := by linarith
      positivity
    linarith
  -- Rule out `s.lam = 0` using `ψ₀ = 0` and `ψ₀ = 1`
  have hlam_ne : s.lam ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by simp [a, h0]
    have hb_zero : ∀ ψ₀ : ℝ, b ψ₀ = 0 := by
      intro ψ₀
      let d₀ := donate s i₀ 0 ψ₀
      have h1 := hmax ψ₀ (d₀ + 1)
      have h2 := hmax ψ₀ (d₀ - 1)
      rw [ha0] at h1 h2
      linarith
    have h0' := hb_zero 0
    have h1' := hb_zero 1
    dsimp only [b] at h0' h1'
    linarith
  exact lt_of_le_of_ne hlam_nonneg hlam_ne.symm

/-- Extract coefficients of a profile satisfying the `(A3)` formulas. -/
private lemma coeffs_of_eqA3 {m n : ℕ} (P : Params m n) (s : Profile m n)
    (ht : ∀ j v, trade s j v =
      -(m * P.ψbar / ((1 + m + n) * s.lam * P.τo)) + s.α / ((1 + m + n) * s.lam) -
        v * (((1 + m) * P.τo - m * (1 - P.τc)) / ((1 + m + n) * s.lam * P.τo)))
    (hd : ∀ i v ψ, donate s i v ψ =
      ((1 + n) * (ψ + P.ψbar) + m * (ψ - P.ψbar)) / (2 * (1 + m + n) * s.lam * P.omega * P.τo) +
        s.α / ((1 + m + n) * s.lam * P.omega) -
        v * (((1 + n) * (1 - P.τc) - n * P.τo) / ((1 + m + n) * s.lam * P.omega * P.τo)))
    (hN : P.N ≠ 0) (hlam : s.lam ≠ 0) (hω : P.omega ≠ 0) (hτo : P.τo ≠ 0) :
    (∀ j, s.xConst j = -(m * P.ψbar / (P.N * s.lam * P.τo)) + s.α / (P.N * s.lam)) ∧
    (∀ j, s.xSlope j = -(P.A / (P.N * s.lam * P.τo))) ∧
    (∀ i, s.dConst i = ((1 + n - m) * P.ψbar) / (2 * P.N * s.lam * P.omega * P.τo) +
      s.α / (P.N * s.lam * P.omega)) ∧
    (∀ i, s.dSlope i = -(((1 + n) * (1 - P.τc) - n * P.τo) / (P.N * s.lam * P.omega * P.τo))) ∧
    (∀ i, s.dTaste i = 1 / (2 * s.lam * P.omega * P.τo)) := by
  have hxConst : ∀ j, s.xConst j = -(m * P.ψbar / (P.N * s.lam * P.τo)) + s.α / (P.N * s.lam) := by
    intro j
    have h0 := ht j 0
    simp only [trade, mul_zero, add_zero, zero_mul, sub_zero] at h0
    simpa [Params.N] using h0
  have hxSlope : ∀ j, s.xSlope j = -(P.A / (P.N * s.lam * P.τo)) := by
    intro j
    have h1 := ht j 1
    simp only [trade, mul_one, one_mul] at h1
    rw [hxConst j] at h1
    unfold Params.N at h1 ⊢
    unfold Params.A
    linarith
  have hdConst : ∀ i, s.dConst i = ((1 + n - m) * P.ψbar) / (2 * P.N * s.lam * P.omega * P.τo) +
      s.α / (P.N * s.lam * P.omega) := by
    intro i
    have h00 := hd i 0 0
    simp only [donate, mul_zero, add_zero, zero_mul, sub_zero, zero_add, zero_sub] at h00
    rw [h00]
    unfold Params.N at hN ⊢
    field_simp [hN, hlam, hω, hτo]
    ring
  have hdSlope : ∀ i, s.dSlope i =
      -(((1 + n) * (1 - P.τc) - n * P.τo) / (P.N * s.lam * P.omega * P.τo)) := by
    intro i
    have h10 := hd i 1 0
    simp only [donate, mul_one, mul_zero, add_zero, one_mul, zero_add, zero_sub] at h10
    have h00 := hd i 0 0
    simp only [donate, mul_zero, add_zero, zero_mul, sub_zero, zero_add, zero_sub] at h00
    unfold Params.N
    linarith
  have hdTaste : ∀ i, s.dTaste i = 1 / (2 * s.lam * P.omega * P.τo) := by
    intro i
    have h01 := hd i 0 1
    simp only [donate, mul_zero, add_zero, mul_one, zero_mul, sub_zero] at h01
    have h00 := hd i 0 0
    simp only [donate, mul_zero, add_zero, zero_mul, sub_zero, zero_add, zero_sub] at h00
    have hdiff : s.dTaste i =
        ((1 + (n : ℝ)) * (1 + P.ψbar) + (m : ℝ) * (1 - P.ψbar)) /
          (2 * (1 + m + n) * s.lam * P.omega * P.τo) -
        ((1 + (n : ℝ)) * P.ψbar + (m : ℝ) * -P.ψbar) /
          (2 * (1 + m + n) * s.lam * P.omega * P.τo) := by
      linarith
    rw [hdiff]
    unfold Params.N at hN
    field_simp [hN, hlam, hω, hτo]
    ring
  exact ⟨hxConst, hxSlope, hdConst, hdSlope, hdTaste⟩

end Prop1Helpers

open InsiderDonations

theorem solution {m n : ℕ} (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo)
    (s : Profile m n) :
    IsLinEq P s ↔
      (∀ j v, trade s j v = (P.vbar - v) * P.A / ((1 + m + n) * lamStar P * P.τo)) ∧
      (∀ i v ψ, donate s i v ψ =
        (P.vbar - v) * P.A / ((1 + m + n) * lamStar P * P.omega * P.τo) -
          v * ((1 - P.τc) / P.τo - 1) / (lamStar P * P.omega) +
          (ψ + P.ψbar) / (2 * lamStar P * P.omega * P.τo)) ∧
      s.α = alphaStar P ∧ s.lam = lamStar P := by
  have ⟨hm, hN, hB, hA, hrad, hlamStar, hA_add_B⟩ := standing_facts P hP hτo
  have hσv : 0 < P.σv := hP.2.2.2.2.1
  have hσu : 0 < P.σu := hP.2.2.2.2.2.1
  have hω : 0 < P.omega := hP.2.2.2.2.2.2.2.1
  have hN_ne : P.N ≠ 0 := hN.ne'
  have hω_ne : P.omega ≠ 0 := hω.ne'
  have hτo_ne : P.τo ≠ 0 := hτo.ne'
  have hσu_ne : P.σu ≠ 0 := hσu.ne'
  have hlamStar_ne : lamStar P ≠ 0 := hlamStar.ne'
  have hlamStar_sq : (2 * P.N * P.σu * P.τo * lamStar P) ^ 2 =
      4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
    unfold lamStar
    have hden : 2 * P.N * P.σu * P.τo ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hden, Real.sq_sqrt hrad.le]
  constructor
  · -- Forward direction: `IsLinEq P s → closed form`
    rintro ⟨ht, hd, hme⟩
    have hlam : 0 < s.lam := lam_pos_of_donorOptimal P hP hτo s hd
    have hlam_ne : s.lam ≠ 0 := hlam.ne'
    have ⟨htA3, hdA3⟩ := (eq_A3 P hP hτo s hlam).1 ⟨ht, hd⟩
    have ⟨hxC, hxS, hdC, hdS, hdT⟩ := coeffs_of_eqA3 P s htA3 hdA3 hN_ne hlam_ne hω_ne hτo_ne
    have ⟨hEy, hc, hV, _, hME_iff⟩ := eq_A4 P hP s
    have ⟨hlam_eq, hα_eq⟩ := hME_iff.1 hme
    -- Compute `β`, `c`, `V`, `Ey`
    have hβ : ∑ j, s.xSlope j + P.omega * ∑ i, s.dSlope i = -P.B / (P.N * s.lam * P.τo) := by
      simp only [hxS, hdS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Params.N at hN_ne ⊢
      unfold Params.A Params.B
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hc_val : cov[fun ω => ω.1, orderFlow P s; law P] =
        -P.B * P.σv ^ 2 / (P.N * s.lam * P.τo) := by
      rw [hc, hβ]; ring
    have hV_val : Var[orderFlow P s; law P] =
        (4 * P.B ^ 2 * P.σv ^ 2 + 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 +
          m * P.N ^ 2 * P.σψ ^ 2) / (4 * P.N ^ 2 * s.lam ^ 2 * P.τo ^ 2) := by
      rw [hV, hβ]
      simp only [hdT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hV_pos : 0 < Var[orderFlow P s; law P] := by
      rw [hV_val]
      have h1 : 0 ≤ 4 * P.B ^ 2 * P.σv ^ 2 := by positivity
      have h2 : 0 < 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 := by positivity
      have h3 : 0 ≤ (m : ℝ) * P.N ^ 2 * P.σψ ^ 2 := by positivity
      exact div_pos (by linarith) (by positivity)
    -- Solve for `s.lam = lamStar P`
    have hlam_sq : (2 * P.N * P.σu * P.τo * s.lam) ^ 2 =
        4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
      have hmul : s.lam * Var[orderFlow P s; law P] = -cov[fun ω => ω.1, orderFlow P s; law P] := by
        rw [hlam_eq]
        field_simp [hV_pos.ne']
      rw [hV_val, hc_val] at hmul
      have h1 : s.lam * (4 * P.B ^ 2 * P.σv ^ 2 + 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 +
          m * P.N ^ 2 * P.σψ ^ 2) / (4 * P.N ^ 2 * s.lam ^ 2 * P.τo ^ 2) =
          P.B * P.σv ^ 2 / (P.N * s.lam * P.τo) := by
        simpa [mul_div_assoc, neg_div, neg_neg] using hmul
      field_simp [hN_ne, hlam_ne, hτo_ne] at h1
      have hNT : 4 * P.B * P.σv ^ 2 * P.N * P.τo =
          4 * P.σv ^ 2 * P.A * P.B + 4 * P.B ^ 2 * P.σv ^ 2 := by
        calc
          4 * P.B * P.σv ^ 2 * P.N * P.τo = 4 * P.B * P.σv ^ 2 * (P.N * P.τo) := by ring
          _ = 4 * P.B * P.σv ^ 2 * (P.A + P.B) := by rw [← hA_add_B]
          _ = 4 * P.σv ^ 2 * P.A * P.B + 4 * P.B ^ 2 * P.σv ^ 2 := by ring
      have hpow : (2 * P.N * P.σu * P.τo * s.lam) ^ 2 =
          4 * (s.lam ^ 2 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2) := by ring
      have hpsi : (m : ℝ) * P.N ^ 2 * P.σψ ^ 2 = P.N ^ 2 * (m : ℝ) * P.σψ ^ 2 := by ring
      linarith
    have hs_lam : s.lam = lamStar P := by
      unfold lamStar
      have hpos : 0 ≤ 2 * P.N * P.σu * P.τo * s.lam := by positivity
      have hsqrt : 2 * P.N * P.σu * P.τo * s.lam =
          Real.sqrt (4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2) := by
        rw [← hlam_sq, Real.sqrt_sq hpos]
      have hden : 2 * P.N * P.σu * P.τo ≠ 0 := by positivity
      exact (eq_div_iff hden).mpr (by linarith)
    -- Solve for `s.α = alphaStar P`
    have hEy_val : ∫ ω, orderFlow P s ω ∂(law P) =
        (m * P.ψbar + (m + n) * s.α * P.τo - P.B * P.vbar) / (P.N * s.lam * P.τo) := by
      rw [hEy, hβ]
      simp only [hxC, hdC, hdT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Params.N at hN_ne ⊢
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hs_α : s.α = alphaStar P := by
      have h1 : s.α = P.vbar + s.lam * ∫ ω, orderFlow P s ω ∂(law P) := by
        rw [hα_eq, hlam_eq]; ring
      rw [hEy_val] at h1
      have h2 : P.N * P.τo * s.α =
          P.N * P.τo * P.vbar + (m * P.ψbar + (m + n) * s.α * P.τo - P.B * P.vbar) := by
        field_simp [hN_ne, hlam_ne, hτo_ne] at h1
        linarith
      unfold alphaStar
      have hNT : P.N * P.τo = P.A + P.B := hA_add_B.symm
      have hN_sub : P.N * P.τo * s.α - (m + n) * s.α * P.τo = P.τo * s.α := by
        unfold Params.N; ring
      have hRHS : P.N * P.τo * P.vbar - P.B * P.vbar = P.A * P.vbar := by
        rw [hNT]; ring
      field_simp [hτo_ne]
      linarith
    -- Substitute `s.α = alphaStar P`, `s.lam = lamStar P` into `(A3)` formulas
    refine ⟨?_, ?_, hs_α, hs_lam⟩
    · intro j v
      rw [htA3 j v, hs_α, hs_lam]
      unfold Params.N at hN_ne
      unfold alphaStar Params.A
      field_simp [hN_ne, hlamStar_ne, hτo_ne]
      ring
    · intro i v ψ
      rw [hdA3 i v ψ, hs_α, hs_lam]
      unfold Params.N at hN_ne
      unfold alphaStar Params.A
      field_simp [hN_ne, hlamStar_ne, hω_ne, hτo_ne]
      ring
  · -- Backward direction: `closed form → IsLinEq P s`
    rintro ⟨htrade, hdonate, hs_α, hs_lam⟩
    have hlam : 0 < s.lam := by rw [hs_lam]; exact hlamStar
    have hlam_ne : s.lam ≠ 0 := hlam.ne'
    -- Verify `(A3)` formulas to obtain `TraderOptimal P s ∧ DonorOptimal P s`
    have htA3 : ∀ j v, trade s j v =
        -(m * P.ψbar / ((1 + m + n) * s.lam * P.τo)) + s.α / ((1 + m + n) * s.lam) -
          v * (((1 + m) * P.τo - m * (1 - P.τc)) / ((1 + m + n) * s.lam * P.τo)) := by
      intro j v
      rw [htrade j v, hs_α, hs_lam]
      unfold Params.N at hN_ne
      unfold alphaStar Params.A
      field_simp [hN_ne, hlamStar_ne, hτo_ne]
      ring
    have hdA3 : ∀ i v ψ, donate s i v ψ =
        ((1 + n) * (ψ + P.ψbar) + m * (ψ - P.ψbar)) / (2 * (1 + m + n) * s.lam * P.omega * P.τo) +
          s.α / ((1 + m + n) * s.lam * P.omega) -
          v * (((1 + n) * (1 - P.τc) - n * P.τo) / ((1 + m + n) * s.lam * P.omega * P.τo)) := by
      intro i v ψ
      rw [hdonate i v ψ, hs_α, hs_lam]
      unfold Params.N at hN_ne
      unfold alphaStar Params.A
      field_simp [hN_ne, hlamStar_ne, hω_ne, hτo_ne]
      ring
    have ⟨ht_opt, hd_opt⟩ := (eq_A3 P hP hτo s hlam).2 ⟨htA3, hdA3⟩
    -- Verify `(A4)` market efficiency conditions
    have ⟨hxC, hxS, hdC, hdS, hdT⟩ := coeffs_of_eqA3 P s htA3 hdA3 hN_ne hlam_ne hω_ne hτo_ne
    have ⟨hEy, hc, hV, _, hME_iff⟩ := eq_A4 P hP s
    have hβ : ∑ j, s.xSlope j + P.omega * ∑ i, s.dSlope i = -P.B / (P.N * s.lam * P.τo) := by
      simp only [hxS, hdS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Params.N at hN_ne ⊢
      unfold Params.A Params.B
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hc_val : cov[fun ω => ω.1, orderFlow P s; law P] =
        -P.B * P.σv ^ 2 / (P.N * s.lam * P.τo) := by
      rw [hc, hβ]; ring
    have hV_val : Var[orderFlow P s; law P] =
        (4 * P.B ^ 2 * P.σv ^ 2 + 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 +
          m * P.N ^ 2 * P.σψ ^ 2) / (4 * P.N ^ 2 * s.lam ^ 2 * P.τo ^ 2) := by
      rw [hV, hβ]
      simp only [hdT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hV_pos : 0 < Var[orderFlow P s; law P] := by
      rw [hV_val]
      have h1 : 0 ≤ 4 * P.B ^ 2 * P.σv ^ 2 := by positivity
      have h2 : 0 < 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 := by positivity
      have h3 : 0 ≤ (m : ℝ) * P.N ^ 2 * P.σψ ^ 2 := by positivity
      exact div_pos (by linarith) (by positivity)
    have hlam_cond : s.lam = -(cov[fun ω => ω.1, orderFlow P s; law P] /
        Var[orderFlow P s; law P]) := by
      rw [hc_val, hV_val]
      have hV_ne : (4 * P.B ^ 2 * P.σv ^ 2 + 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 +
          m * P.N ^ 2 * P.σψ ^ 2) / (4 * P.N ^ 2 * s.lam ^ 2 * P.τo ^ 2) ≠ 0 := by
        rw [← hV_val]; exact hV_pos.ne'
      have hnum_ne : 4 * P.B ^ 2 * P.σv ^ 2 + 4 * P.N ^ 2 * P.σu ^ 2 * P.τo ^ 2 * s.lam ^ 2 +
          m * P.N ^ 2 * P.σψ ^ 2 ≠ 0 := by
        intro h0; apply hV_ne; simp [h0]
      field_simp [hN_ne, hlam_ne, hτo_ne, hnum_ne]
      have hsq : 4 * (s.lam ^ 2 * P.N ^ 2 * P.τo ^ 2 * P.σu ^ 2) =
          4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
        rw [hs_lam]
        have hpow : (2 * P.N * P.σu * P.τo * lamStar P) ^ 2 =
            4 * (lamStar P ^ 2 * P.N ^ 2 * P.τo ^ 2 * P.σu ^ 2) := by ring
        linarith [hlamStar_sq]
      have hNT : P.B * P.σv ^ 2 * P.N * P.τo * 4 =
          4 * P.σv ^ 2 * P.A * P.B + 4 * P.B ^ 2 * P.σv ^ 2 := by
        calc
          P.B * P.σv ^ 2 * P.N * P.τo * 4 = 4 * P.B * P.σv ^ 2 * (P.N * P.τo) := by ring
          _ = 4 * P.B * P.σv ^ 2 * (P.A + P.B) := by rw [← hA_add_B]
          _ = 4 * P.σv ^ 2 * P.A * P.B + 4 * P.B ^ 2 * P.σv ^ 2 := by ring
      have hpsi : (m : ℝ) * P.N ^ 2 * P.σψ ^ 2 = P.N ^ 2 * (m : ℝ) * P.σψ ^ 2 := by ring
      linarith
    have hEy_val : ∫ ω, orderFlow P s ω ∂(law P) =
        (m * P.ψbar + (m + n) * s.α * P.τo - P.B * P.vbar) / (P.N * s.lam * P.τo) := by
      rw [hEy, hβ]
      simp only [hxC, hdC, hdT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Params.N at hN_ne ⊢
      field_simp [hN_ne, hlam_ne, hω_ne, hτo_ne]
      ring
    have hα_cond : s.α = P.vbar - cov[fun ω => ω.1, orderFlow P s; law P] /
        Var[orderFlow P s; law P] * ∫ ω, orderFlow P s ω ∂(law P) := by
      have hdiv : -(cov[fun ω => ω.1, orderFlow P s; law P] / Var[orderFlow P s; law P]) = s.lam :=
        hlam_cond.symm
      have hrew : P.vbar - cov[fun ω => ω.1, orderFlow P s; law P] /
          Var[orderFlow P s; law P] * ∫ ω, orderFlow P s ω ∂(law P) =
          P.vbar + s.lam * ∫ ω, orderFlow P s ω ∂(law P) := by
        rw [← hdiv]; ring
      rw [hrew, hEy_val, hs_α]
      unfold alphaStar Params.N at hN_ne ⊢
      unfold Params.A Params.B
      field_simp [hN_ne, hlam_ne, hτo_ne]
      ring
    exact ⟨ht_opt, hd_opt, hME_iff.2 ⟨hlam_cond, hα_cond⟩⟩
