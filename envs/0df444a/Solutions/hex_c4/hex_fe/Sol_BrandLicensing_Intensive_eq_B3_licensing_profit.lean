-- Prove2me | solution 1 for BrandLicensing.Intensive.eq_B3_licensing_profit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:04:11.537653+00:00
-- url     : https://prove2.me/submissions/01a45b9f-3e1a-4041-a990-48ce16638b98

import Mathlib
import Definitions.hex_a1.hex_3c.Def_BrandLicensing_Intensive_Model

open BrandLicensing.Intensive

/-- Owner profit when the margin `(1 − α)c − s` is non-negative: a concave quadratic in `s`. -/
lemma bl15_inner (P : Params) (hr1 : P.ρ < 1) (c s : ℝ) (hs : s ≤ (1 - P.α) * c) :
    piOwnerLic P c s (eE12 P c s) =
      (P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4
          - (s - s13 P c) ^ 2) := by
  have h2 : (0 : ℝ) < 2 - P.ρ := by linarith
  have hX : 0 ≤ (1 - P.α) * c - s := by linarith
  have he : eE12 P c s = P.ρ / (2 - P.ρ) * ((1 - P.α) * c - s) := by
    unfold eE12; rw [max_eq_left hX]
  have hq : 0 ≤ (1 - P.α) * c + eE12 P c s - s := by
    rw [he]
    have hk : (1 - P.α) * c + P.ρ / (2 - P.ρ) * ((1 - P.α) * c - s) - s
        = 2 / (2 - P.ρ) * ((1 - P.α) * c - s) := by field_simp; ring
    rw [hk]; positivity
  unfold piOwnerLic vC
  rw [max_eq_left hq, he, s13]
  field_simp
  ring

/-- Owner profit when the margin is negative: no extension sales, no licensee effort. -/
lemma bl15_outer (P : Params) (c s : ℝ) (hs : (1 - P.α) * c < s) :
    piOwnerLic P c s (eE12 P c s) =
      P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2 := by
  have he : eE12 P c s = 0 := by
    unfold eE12; rw [max_eq_right (by linarith)]; ring
  unfold piOwnerLic vC
  rw [he, max_eq_right (by linarith)]
  ring

/-- (13), copied from the accepted proof: the unique optimal royalty. -/
lemma bl15_royalty (P : Params) (hP : P.Standing) (hρ : 0 < P.ρ) (hα : P.α < 1)
    (c : ℝ) (hc : 0 < c) (hcl : P.lam * P.μ ≤ c) (s : ℝ) :
    (∀ s', 0 ≤ s' → piOwnerLic P c s' (eE12 P c s') ≤ piOwnerLic P c s (eE12 P c s)) →
      s = s13 P c := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  set C := P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2 with hC
  set k := P.ρ / (2 - P.ρ) with hk
  set W := ((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4 with hW
  have hkpos : 0 < k := div_pos hρ (by linarith)
  have hb : 0 < 1 - P.α := by linarith
  have hWpos : 0 < W := by
    have : 0 < (1 - P.α) * c + P.μ * P.lam * (1 - P.α) := by
      have : 0 ≤ P.μ * P.lam * (1 - P.α) := by positivity
      have : 0 < (1 - P.α) * c := by positivity
      linarith
    positivity
  have hs13_nn : 0 ≤ s13 P c := by
    unfold s13
    have : 0 ≤ c - P.lam * P.μ := by linarith
    positivity
  have hs13_le : s13 P c ≤ (1 - P.α) * c := by
    unfold s13
    have : 0 ≤ P.lam * P.μ := by positivity
    nlinarith
  have hmax : piOwnerLic P c (s13 P c) (eE12 P c (s13 P c)) = C + k * W := by
    rw [bl15_inner P hr1 c _ hs13_le]; ring
  intro H
  have h1 := H _ hs13_nn
  rw [hmax] at h1
  rcases le_or_gt s ((1 - P.α) * c) with h | h
  · rw [bl15_inner P hr1 c s h] at h1
    have hsq : k * (s - s13 P c) ^ 2 ≤ 0 := by nlinarith
    have : (s - s13 P c) ^ 2 = 0 := by
      have := (mul_nonpos_iff_pos_imp_nonpos.mp hsq).1 hkpos
      nlinarith [sq_nonneg (s - s13 P c)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rw [bl15_outer P c s h] at h1
    have : 0 < k * W := mul_pos hkpos hWpos
    linarith

/-- (12): `eE12` maximizes the licensee's profit, with a quadratic gap. -/
lemma bl15_licensee (P : Params) (hr0 : 0 ≤ P.ρ) (hr1 : P.ρ < 1) (c s e : ℝ) (he : 0 ≤ e) :
    piLicensee P c s e + (2 - P.ρ) / 4 * (e - eE12 P c s) ^ 2
      ≤ piLicensee P c s (eE12 P c s) := by
  have h2 : (0 : ℝ) < 2 - P.ρ := by linarith
  unfold piLicensee piM
  rcases le_or_gt 0 ((1 - P.α) * c - s) with hm | hm
  · have hE : eE12 P c s = P.ρ / (2 - P.ρ) * ((1 - P.α) * c - s) := by
      unfold eE12; rw [max_eq_left hm]
    have hEnn : 0 ≤ eE12 P c s := by rw [hE]; positivity
    rw [max_eq_left (by linarith), max_eq_left (by linarith), hE]
    field_simp
    ring_nf
    exact le_refl _
  · have hE : eE12 P c s = 0 := by
      unfold eE12; rw [max_eq_right hm.le]; ring
    rw [hE, max_eq_right (by linarith : 0 + (1 - P.α) * c - s ≤ 0)]
    have hM0 : 0 ≤ max (e + (1 - P.α) * c - s) 0 := le_max_right _ _
    have hMe : max (e + (1 - P.α) * c - s) 0 ≤ e := max_le (by linarith) he
    have : max (e + (1 - P.α) * c - s) 0 ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hM0 hMe 2
    nlinarith

/-- The owner's value of core effort `c`: an upper bound for every royalty. -/
lemma bl15_bound (P : Params) (hP : P.Standing) (c s : ℝ) :
    piOwnerLic P c s (eE12 P c s) ≤
      (P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4) := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  have hk : 0 ≤ P.ρ / (2 - P.ρ) := div_nonneg hr0 (by linarith)
  rcases le_or_gt s ((1 - P.α) * c) with h | h
  · rw [bl15_inner P hr1 c s h]
    nlinarith [mul_nonneg hk (sq_nonneg (s - s13 P c))]
  · rw [bl15_outer P c s h]
    have := mul_nonneg hk (by positivity :
      (0:ℝ) ≤ ((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4)
    linarith

/-- `max (s13 c) 0` is an optimal royalty for every `c ≥ 0`. -/
lemma bl15_royalty_opt (P : Params) (hP : P.Standing) (c : ℝ) (hc : 0 ≤ c) (s : ℝ)
    (hs : 0 ≤ s) :
    piOwnerLic P c s (eE12 P c s) ≤
      piOwnerLic P c (max (s13 P c) 0) (eE12 P c (max (s13 P c) 0)) := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  have hk : 0 ≤ P.ρ / (2 - P.ρ) := div_nonneg hr0 (by linarith)
  have hb : 0 ≤ 1 - P.α := by linarith
  have hlm : 0 ≤ P.lam * P.μ := by positivity
  have hs13 : s13 P c ≤ (1 - P.α) * c := by
    unfold s13; nlinarith [mul_nonneg hb hc, mul_nonneg hb hlm]
  have hst : max (s13 P c) 0 ≤ (1 - P.α) * c := max_le hs13 (by positivity)
  rw [bl15_inner P hr1 c _ hst]
  have key : (max (s13 P c) 0 - s13 P c) ^ 2 ≤
      ((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4 ∧
      ∀ s', 0 ≤ s' → (max (s13 P c) 0 - s13 P c) ^ 2 ≤ (s' - s13 P c) ^ 2 := by
    rcases le_total 0 (s13 P c) with h | h
    · rw [max_eq_left h, sub_self]
      exact ⟨by rw [zero_pow two_ne_zero]; positivity,
        fun s' _ => by rw [zero_pow two_ne_zero]; positivity⟩
    · rw [max_eq_right h]
      refine ⟨?_, fun s' hs' => by nlinarith⟩
      have : ((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4 - (0 - s13 P c) ^ 2
          = (1 - P.α) ^ 2 * (P.lam * P.μ) * c := by unfold s13; ring
      have : 0 ≤ (1 - P.α) ^ 2 * (P.lam * P.μ) * c := by positivity
      linarith
  rcases le_or_gt s ((1 - P.α) * c) with h | h
  · rw [bl15_inner P hr1 c s h]
    nlinarith [mul_le_mul_of_nonneg_left (key.2 s hs) hk]
  · rw [bl15_outer P c s h]
    nlinarith [mul_le_mul_of_nonneg_left key.1 hk]

lemma bl15_D_pos (P : Params) (hP : P.Standing) : 0 < Dlic P := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  unfold Dlic
  have : (1 - P.α) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The upper bound is a concave quadratic in `c` with peak `eCL_cf`. -/
lemma bl15_peak (P : Params) (hP : P.Standing) (c : ℝ) :
    ((P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4))
      + Dlic P / (4 * (2 - P.ρ)) * (c - eCL_cf P) ^ 2 =
    (P.μ * eCL_cf P - P.μ * P.lam * (1 - P.α) * P.ε - eCL_cf P ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * eCL_cf P + P.μ * P.lam * (1 - P.α)) ^ 2 / 4) := by
  have hD := bl15_D_pos P hP
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  have h2 : (2 - P.ρ) ≠ 0 := by linarith
  have hD' : 4 - P.ρ * (3 - P.α * (2 - P.α)) ≠ 0 := by unfold Dlic at hD; nlinarith
  unfold eCL_cf Dlic
  field_simp
  ring

lemma bl15_spe (P : Params) (hP : P.Standing) :
    (∃ σ : LicProfile, BrandLicensing.Intensive.IsLicensingSPE P σ) ∧
    ∀ σ : LicProfile, BrandLicensing.Intensive.IsLicensingSPE P σ →
      σ.eC = eCL_cf P ∧ σ.eEL = eEL_cf P ∧ (0 < P.ρ → P.α < 1 → σ.sL = sL_cf P) := by
  have hD := bl15_D_pos P hP
  have hP' := hP
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP'
  have h2 : (0 : ℝ) < 2 - P.ρ := by linarith
  have hDD : Dlic P = 4 - P.ρ * (3 - P.α * (2 - P.α)) := by unfold Dlic; ring
  have hcs : eCL_cf P = P.μ * (4 - P.ρ * (2 - P.lam * (1 - P.α) ^ 2)) / Dlic P := by
    rw [hDD]; rfl
  have hcpos : 0 < eCL_cf P := by
    rw [hcs]; apply div_pos _ hD
    have : 0 ≤ P.ρ * P.lam * (1 - P.α) ^ 2 := by positivity
    nlinarith
  have hcl : P.lam * P.μ ≤ eCL_cf P := by
    rw [hcs, le_div_iff₀ hD]
    unfold Dlic
    have : 0 ≤ P.μ * ((4 - 2 * P.ρ) * (1 - P.lam) + 2 * P.ρ * P.lam * (1 - P.α) ^ 2) := by
      have : 0 ≤ 4 - 2 * P.ρ := by linarith
      have : 0 ≤ 1 - P.lam := by linarith
      positivity
    nlinarith
  have hb : 0 ≤ 1 - P.α := by linarith
  have hs13nn : 0 ≤ s13 P (eCL_cf P) := by
    unfold s13; have : 0 ≤ eCL_cf P - P.lam * P.μ := by linarith
    positivity
  have hs13le : s13 P (eCL_cf P) ≤ (1 - P.α) * eCL_cf P := by
    unfold s13; nlinarith [mul_nonneg hb (by positivity : (0:ℝ) ≤ P.lam * P.μ)]
  set G : ℝ → ℝ := fun c => (P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4) with hG
  have hGpeak : piOwnerLic P (eCL_cf P) (s13 P (eCL_cf P)) (eE12 P (eCL_cf P) (s13 P (eCL_cf P)))
      = G (eCL_cf P) := by
    rw [bl15_inner P hr1 _ _ hs13le]; simp only [hG]; ring
  have hgap : ∀ c, G c + Dlic P / (4 * (2 - P.ρ)) * (c - eCL_cf P) ^ 2 = G (eCL_cf P) :=
    fun c => bl15_peak P hP c
  have hcoef : 0 < Dlic P / (4 * (2 - P.ρ)) := by positivity
  -- in every SPE the licensee plays (12)
  have hσE : ∀ σ : LicProfile, IsLicensingSPE P σ → ∀ c, 0 ≤ c → ∀ s, 0 ≤ s →
      σ.σE c s = eE12 P c s := by
    intro σ hσ c hc s hs
    obtain ⟨h0, hopt⟩ := hσ.1 c hc s hs
    have hE0 : 0 ≤ eE12 P c s := by unfold eE12; positivity
    have h1 := hopt _ hE0
    have h3 := bl15_licensee P hr0 hr1 c s _ h0
    have : (2 - P.ρ) / 4 * (σ.σE c s - eE12 P c s) ^ 2 ≤ 0 := by linarith
    have : (σ.σE c s - eE12 P c s) ^ 2 = 0 := by
      have hq : 0 < (2 - P.ρ) / 4 := by positivity
      nlinarith [sq_nonneg (σ.σE c s - eE12 P c s)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  refine ⟨⟨⟨fun c s => eE12 P c s, fun c => max (s13 P c) 0, eCL_cf P⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc s hs
    refine ⟨by simp only; unfold eE12; positivity, fun e he => ?_⟩
    have := bl15_licensee P hr0 hr1 c s e he
    have : 0 ≤ (2 - P.ρ) / 4 * (e - eE12 P c s) ^ 2 := by positivity
    simp only; linarith
  · intro c hc
    exact ⟨le_max_right _ _, fun s hs => bl15_royalty_opt P hP c hc s hs⟩
  · exact hcpos.le
  · intro c hc
    simp only
    rw [max_eq_left hs13nn, hGpeak]
    have h4 : _ ≤ G c := bl15_bound P hP c (max (s13 P c) 0)
    have := hgap c
    have : 0 ≤ Dlic P / (4 * (2 - P.ρ)) * (c - eCL_cf P) ^ 2 := by positivity
    linarith
  · intro σ hσ
    have hE := hσE σ hσ
    obtain ⟨_, hS, heC, hC⟩ := hσ
    -- core effort
    have heq : σ.eC = eCL_cf P := by
      have hsnn := (hS _ heC).1
      have h1 := hC _ hcpos.le
      have h2' := (hS _ hcpos.le).2 _ hs13nn
      rw [hE _ hcpos.le _ hs13nn, hE _ hcpos.le _ (hS _ hcpos.le).1] at h2'
      rw [hE _ hcpos.le _ (hS _ hcpos.le).1, hE _ heC _ hsnn] at h1
      have h4 : _ ≤ G σ.eC := bl15_bound P hP σ.eC (σ.σs σ.eC)
      have h5 := hgap σ.eC
      rw [hGpeak] at h2'
      have h6 : Dlic P / (4 * (2 - P.ρ)) * (σ.eC - eCL_cf P) ^ 2 ≤ 0 := by linarith
      have : (σ.eC - eCL_cf P) ^ 2 = 0 :=
        le_antisymm ((mul_nonpos_iff_pos_imp_nonpos.mp h6).1 hcoef) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    have hsL : 0 < P.ρ → P.α < 1 → σ.sL = s13 P (eCL_cf P) := by
      intro hρ hα
      unfold LicProfile.sL
      rw [heq]
      apply bl15_royalty P hP hρ hα _ hcpos hcl
      intro s' hs'
      have := (hS _ hcpos.le).2 s' hs'
      rwa [hE _ hcpos.le _ hs', hE _ hcpos.le _ (hS _ hcpos.le).1] at this
    have h2ne : (2 - P.ρ) ≠ 0 := h2.ne'
    have hDne : Dlic P ≠ 0 := hD.ne'
    refine ⟨heq, ?_, ?_⟩
    · unfold LicProfile.eEL
      rw [hE _ heC _ (hS _ heC).1]
      rcases lt_or_eq_of_le hr0 with hρ | hρ
      · rcases lt_or_eq_of_le ha1 with hα | hα
        · have := hsL hρ hα
          unfold LicProfile.sL at this
          rw [this, heq]
          unfold eE12
          rw [max_eq_left (by linarith)]
          rw [hcs]; unfold s13 eEL_cf
          field_simp
          unfold Dlic
          ring
        · unfold eE12 eEL_cf
          rw [hα, max_eq_right (by simp; exact (hS _ heC).1)]
          ring
      · unfold eE12 eEL_cf
        rw [← hρ]; ring
    · intro hρ hα
      rw [hsL hρ hα, hcs]
      unfold s13 sL_cf
      field_simp
      unfold Dlic
      ring


/-- The owner's profit at the closed forms (15), (B.1), (B.2) is (B.3). -/
lemma blB3_closed (P : Params) (hP : P.Standing) :
    piOwnerLic P (eCL_cf P) (sL_cf P) (eEL_cf P) = piL_cf P := by
  have hD : 0 < Dlic P := bl15_D_pos P hP
  obtain ⟨ha0, ha1, -, hm, hr0, hr1, hl0, -, -⟩ := hP
  have hD' : 4 - P.ρ * (3 - P.α * (2 - P.α)) = Dlic P := by unfold Dlic; ring
  have hmarg : (1 - P.α) * eCL_cf P + eEL_cf P - sL_cf P
      = 2 * P.μ * (1 - P.α) * (1 + P.lam) / Dlic P := by
    unfold eCL_cf eEL_cf sL_cf; rw [hD']; field_simp; ring
  have hnn : 0 ≤ (1 - P.α) * eCL_cf P + eEL_cf P - sL_cf P := by
    rw [hmarg]; apply div_nonneg _ hD.le
    have : 0 ≤ 1 - P.α := by linarith
    positivity
  unfold piOwnerLic vC piL_cf
  rw [max_eq_left hnn]
  unfold eCL_cf eEL_cf sL_cf
  rw [hD']
  have hD0 := hD.ne'
  generalize hx : Dlic P = x at hD0 ⊢
  field_simp
  unfold Dlic at hx
  subst hx
  ring

theorem solution (P : Params) (hP : P.Standing) (σ : LicProfile)
    (hσ : IsLicensingSPE P σ) :
    piOwnerLic P σ.eC σ.sL σ.eEL = piL_cf P := by
  obtain ⟨hC, hE, hS⟩ := (bl15_spe P hP).2 σ hσ
  have hs0 : 0 ≤ σ.sL := (hσ.2.1 σ.eC hσ.2.2.1).1
  have hP' := hP
  obtain ⟨ha0, ha1, -, hm, hr0, hr1, hl0, -, -⟩ := hP
  rcases hr0.lt_or_eq with hρ | hρ
  · rcases ha1.lt_or_eq with hα | hα
    · rw [hC, hE, hS hρ hα]; exact blB3_closed P hP'
    · have hE0 : σ.eEL = 0 := by rw [hE]; unfold eEL_cf; rw [hα]; simp
      rw [hC, hE0]
      unfold piOwnerLic vC piL_cf eCL_cf Dlic
      rw [hα, max_eq_right (by simp; linarith)]
      have h1 : (4 : ℝ) - P.ρ * (3 - 1 * (2 - 1)) = 4 - 2 * P.ρ := by ring
      have h2 : (4 : ℝ) - (3 - (2 - 1) * 1) * P.ρ = 4 - 2 * P.ρ := by ring
      have h3 : (4 : ℝ) - 2 * P.ρ ≠ 0 := by linarith
      rw [h1, h2]
      norm_num
      field_simp
      ring
  · have hE0 : σ.eEL = 0 := by rw [hE]; unfold eEL_cf; rw [← hρ]; simp
    rw [hC, hE0]
    unfold piOwnerLic vC piL_cf eCL_cf Dlic
    rw [← hρ]
    field_simp
    ring
