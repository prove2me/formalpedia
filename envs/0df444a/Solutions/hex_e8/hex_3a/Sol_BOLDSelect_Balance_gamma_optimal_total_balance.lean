-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_optimal_total_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:43:41.878609+00:00
-- url     : https://prove2.me/submissions/9c9c7220-e424-48ca-92bb-c4fa567dad4b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- `F(v) - F(v₀) = (A+B) φ(v/v₀)` for the weighted-harmonic-mean minimiser. -/
lemma g7_min (A B p q v : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    A * (((A + B) / (A / p + B / q)) / p - 1 - Real.log (((A + B) / (A / p + B / q)) / p)) +
      B * (((A + B) / (A / p + B / q)) / q - 1 - Real.log (((A + B) / (A / p + B / q)) / q)) ≤
    A * (v / p - 1 - Real.log (v / p)) + B * (v / q - 1 - Real.log (v / q)) := by
  set L := A / p + B / q with hL
  have hL0 : 0 < L := by positivity
  set v0 := (A + B) / L with hv0
  have hv00 : 0 < v0 := by positivity
  have hvL : v0 * L = A + B := by rw [hv0]; field_simp
  have h1 : Real.log (v0 / p) = Real.log v0 - Real.log p := Real.log_div hv00.ne' hp.ne'
  have h2 : Real.log (v0 / q) = Real.log v0 - Real.log q := Real.log_div hv00.ne' hq.ne'
  have h3 : Real.log (v / p) = Real.log v - Real.log p := Real.log_div hv.ne' hp.ne'
  have h4 : Real.log (v / q) = Real.log v - Real.log q := Real.log_div hv.ne' hq.ne'
  have h5 : Real.log (v / v0) = Real.log v - Real.log v0 := Real.log_div hv.ne' hv00.ne'
  have h6 := Real.log_le_sub_one_of_pos (div_pos hv hv00)
  rw [h1, h2, h3, h4]
  have e : A * (v / p) + B * (v / q) - (A * (v0 / p) + B * (v0 / q)) = (A + B) * (v / v0 - 1) := by
    have : A * (v / p) + B * (v / q) = v * L := by rw [hL]; ring
    have h' : A * (v0 / p) + B * (v0 / q) = v0 * L := by rw [hL]; ring
    rw [this, h', ← hvL]; field_simp
  rw [h5] at h6
  have hAB : 0 < A + B := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 hAB.le]

lemma g7_between (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    q < (A + B) / (A / p + B / q) ∧ (A + B) / (A / p + B / q) < p := by
  have hL0 : 0 < A / p + B / q := by positivity
  constructor
  · rw [lt_div_iff₀ hL0]
    have : q * (A / p) < A := by
      rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith
    have h2 : q * (B / q) = B := by field_simp
    nlinarith
  · rw [div_lt_iff₀ hL0, mul_add]
    have h1 : p * (A / p) = A := by field_simp
    have h2 : B < p * (B / q) := by rw [mul_div_assoc', lt_div_iff₀ hq]; nlinarith
    linarith

lemma g7_phi_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ s - 1 - Real.log s := by
  have := Real.log_le_sub_one_of_pos hs; linarith

lemma g11_fderiv {M : ℕ} (xstar x : Fin M) (hx : x ≠ xstar) (k1 k2 m1 m2 : ℝ) (hk1 : 0 < k1)
    (hk2 : 0 < k2) (hm1 : 0 < m1) (hm2 : 0 < m2) (α : Fin M → ℝ) (ha : 0 < α xstar) (ht : 0 < α x) :
    HasFDerivAt (fun γ : Fin M → ℝ =>
      (γ xstar * k1) * ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m1 - 1 -
        Real.log ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m1)) +
      (γ x * k2) * ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m2 - 1 -
        Real.log ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m2)))
      ((k1 * ((α xstar * k1 + α x * k2) / (α xstar * k1 / m1 + α x * k2 / m2) / m1 - 1 -
          Real.log ((α xstar * k1 + α x * k2) / (α xstar * k1 / m1 + α x * k2 / m2) / m1))) •
        ContinuousLinearMap.proj xstar +
       (k2 * ((α xstar * k1 + α x * k2) / (α xstar * k1 / m1 + α x * k2 / m2) / m2 - 1 -
          Real.log ((α xstar * k1 + α x * k2) / (α xstar * k1 / m1 + α x * k2 / m2) / m2))) •
        ContinuousLinearMap.proj x : (Fin M → ℝ) →L[ℝ] ℝ) α := by
  set LN : (Fin M → ℝ) →L[ℝ] ℝ := k1 • ContinuousLinearMap.proj xstar + k2 • ContinuousLinearMap.proj x
    with hLN
  set LD : (Fin M → ℝ) →L[ℝ] ℝ :=
    (k1 / m1) • ContinuousLinearMap.proj xstar + (k2 / m2) • ContinuousLinearMap.proj x with hLD
  set LC : (Fin M → ℝ) →L[ℝ] ℝ := (k1 * Real.log m1) • ContinuousLinearMap.proj xstar +
    (k2 * Real.log m2) • ContinuousLinearMap.proj x with hLC
  have eN : ∀ γ : Fin M → ℝ, LN γ = γ xstar * k1 + γ x * k2 := fun γ => by
    simp [hLN]; ring
  have eD : ∀ γ : Fin M → ℝ, LD γ = γ xstar * k1 / m1 + γ x * k2 / m2 := fun γ => by
    simp [hLD]; ring
  have eC : ∀ γ : Fin M → ℝ, LC γ = γ xstar * (k1 * Real.log m1) + γ x * (k2 * Real.log m2) :=
    fun γ => by simp [hLC]; ring
  have hN0 : 0 < LN α := by rw [eN]; positivity
  have hD0 : 0 < LD α := by rw [eD]; positivity
  -- the simplified form near `α`
  have hev : (fun γ : Fin M → ℝ =>
      (γ xstar * k1) * ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m1 - 1 -
        Real.log ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m1)) +
      (γ x * k2) * ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m2 - 1 -
        Real.log ((γ xstar * k1 + γ x * k2) / (γ xstar * k1 / m1 + γ x * k2 / m2) / m2))) =ᶠ[𝓝 α]
      fun γ => LC γ - LN γ * Real.log (LN γ) + LN γ * Real.log (LD γ) := by
    have h1 : ∀ᶠ γ in 𝓝 α, 0 < LN γ := LN.continuous.continuousAt.eventually (lt_mem_nhds hN0)
    have h2 : ∀ᶠ γ in 𝓝 α, 0 < LD γ := LD.continuous.continuousAt.eventually (lt_mem_nhds hD0)
    filter_upwards [h1, h2] with γ g1 g2
    rw [eN] at g1; rw [eD] at g2
    rw [eC, eN, eD]
    set N := γ xstar * k1 + γ x * k2
    set D := γ xstar * k1 / m1 + γ x * k2 / m2
    rw [Real.log_div (div_pos g1 g2).ne' hm1.ne', Real.log_div (div_pos g1 g2).ne' hm2.ne',
      Real.log_div g1.ne' g2.ne']
    have hND : γ xstar * k1 * (N / D / m1) + γ x * k2 * (N / D / m2) = N := by
      have : γ xstar * k1 * (N / D / m1) + γ x * k2 * (N / D / m2) = N / D * D := by
        simp only [D]; ring
      rw [this, div_mul_cancel₀ _ g2.ne']
    have hNe : N = γ xstar * k1 + γ x * k2 := rfl
    linear_combination hND
  have hd := (LC.hasFDerivAt.sub (LN.hasFDerivAt.mul (LN.hasFDerivAt.log hN0.ne'))).add
    (LN.hasFDerivAt.mul (LD.hasFDerivAt.log hD0.ne'))
  refine (hd.congr_fderiv ?_).congr_of_eventuallyEq hev
  ext δ
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [eN δ, eD δ, eC δ]
  rw [eN α] at hN0 ⊢; rw [eD α] at hD0 ⊢
  set N := α xstar * k1 + α x * k2
  set D := α xstar * k1 / m1 + α x * k2 / m2
  rw [Real.log_div (div_pos hN0 hD0).ne' hm1.ne', Real.log_div (div_pos hN0 hD0).ne' hm2.ne',
    Real.log_div hN0.ne' hD0.ne']
  field_simp
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hne : ∃ x, x ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∃ u : Fin M → ℝ, (∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar)) ∧
      (∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
        ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
        ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) ∧
      ∑ x ∈ univ.erase xstar, rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1 := by
  -- the explicit objective and minimiser
  set F : Fin M → ℝ → ℝ → ℝ → ℝ := fun w a t v =>
    (a * k xstar) * (v / μ xstar - 1 - Real.log (v / μ xstar)) +
      (t * k w) * (v / μ w - 1 - Real.log (v / μ w)) with hF
  set V : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    (a * k xstar + t * k w) / (a * k xstar / μ xstar + t * k w / μ w) with hV
  set G : (Fin M → ℝ) → Fin M → ℝ := fun γ w => F w (γ xstar) (γ w) (V w (γ xstar) (γ w)) with hG
  have hrate : ∀ x v θ, 0 < θ → 0 < v →
      rateE Fam x v θ = ENNReal.ofReal (k x * (v / θ - 1 - Real.log (v / θ))) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_gamma Fam k hk hFam x v θ hθ, if_pos hv]
    exact EReal.real_coe_toENNReal _
  have hmin : ∀ w a t v, 0 < a → 0 < t → 0 < v → F w a t (V w a t) ≤ F w a t v := by
    intro w a t v ha ht hv
    have := g7_min (a * k xstar) (t * k w) (μ xstar) (μ w) v (mul_pos ha (hk _))
      (mul_pos ht (hk _)) (hμpos _) (hμpos _) hv
    simpa only [hF, hV] using this
  have hVbt : ∀ w, w ≠ xstar → ∀ a t, 0 < a → 0 < t → μ w < V w a t ∧ V w a t < μ xstar :=
    fun w hw a t ha ht => g7_between (a * k xstar) (t * k w) (μ xstar) (μ w) (mul_pos ha (hk _))
      (mul_pos ht (hk _)) (hμpos _) (hμpos _) (hxstar w hw)
  have hFnn : ∀ w a t v, 0 ≤ a → 0 ≤ t → 0 < v → 0 ≤ F w a t v := by
    intro w a t v ha ht hv
    have h1 := g7_phi_nonneg _ (div_pos hv (hμpos xstar))
    have h2 := g7_phi_nonneg _ (div_pos hv (hμpos w))
    have := hk xstar; have := hk w
    simp only [hF]; positivity
  have hval : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar → ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
    intro γ hγ w hw v hv
    have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
    have h1 := g7_phi_nonneg _ (div_pos hv0 (hμpos xstar))
    have h2 := g7_phi_nonneg _ (div_pos hv0 (hμpos w))
    have := hk xstar; have := hk w; have := hγ xstar; have := hγ w
    rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
      ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [hF]; ring
  have hinf : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (G γ w) := by
    intro γ hγ w hw
    have hval : ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
      intro v hv
      have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
      have h1 := g7_phi_nonneg _ (div_pos hv0 (hμpos xstar))
      have h2 := g7_phi_nonneg _ (div_pos hv0 (hμpos w))
      have := hk xstar; have := hk w; have := hγ xstar; have := hγ w
      rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
        ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; simp only [hF]; ring
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    apply le_antisymm
    · refine le_trans (iInf₂_le (V w (γ xstar) (γ w)) ⟨b1.le, b2.le⟩) ?_
      rw [hval _ ⟨b1.le, b2.le⟩]
    · refine le_iInf₂ fun v hv => ?_
      rw [hval v hv]
      exact ENNReal.ofReal_le_ofReal (hmin w _ _ v (hγ _) (hγ _) (lt_of_lt_of_le (hμpos w) hv.1))
  obtain ⟨x1, hx1⟩ := hne
  have hopt' : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧
      ∀ x, x ≠ xstar → G β y ≤ G α x := by
    intro β hβ hβ1
    have hS : (univ.erase xstar).Nonempty := ⟨x1, mem_erase.2 ⟨hx1, mem_univ x1⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt β hβ hβ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf β hβ y hy, hinf α hα x0 hx0n] at hle
    have hG0 : 0 ≤ G α x0 := hFnn _ _ _ _ (hα _).le (hα _).le
      ((hμpos x0).trans (hVbt x0 hx0n _ _ (hα _) (hα _)).1)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  set u : Fin M → ℝ := fun x => V x (α xstar) (α x) with hu
  set Pp : Fin M → ℝ := fun x => k xstar * (u x / μ xstar - 1 - Real.log (u x / μ xstar)) with hPp
  set Qq : Fin M → ℝ := fun x => k x * (u x / μ x - 1 - Real.log (u x / μ x)) with hQq
  have hQ : ∀ x, x ≠ xstar → 0 < Qq x := by
    intro x hx
    obtain ⟨b1, _⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    have hv' : 0 < u x := (hμpos x).trans b1
    have hne1 : u x / μ x ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (hμpos x).ne']; exact b1.ne'
    have := Real.log_lt_sub_one_of_pos (div_pos hv' (hμpos x)) hne1
    have := hk x
    simp only [hQq]; nlinarith
  have hP : ∀ x, x ≠ xstar → 0 ≤ Pp x := by
    intro x hx
    obtain ⟨b1, _⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    have h := g7_phi_nonneg _ (div_pos ((hμpos x).trans b1) (hμpos xstar))
    have := hk xstar
    simp only [hPp]; positivity
  have hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (Pp x • ContinuousLinearMap.proj xstar + Qq x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α := fun x hx =>
    g11_fderiv xstar x hx (k xstar) (k x) (μ xstar) (μ x) (hk _) (hk _) (hμpos _) (hμpos _) α
      (hα _) (hα _)
  have hsum := optimal_total_balance_of_hasFDerivAt G xstar α hα hα1 Pp Qq hQ hD hopt'
  refine ⟨u, fun x hx => ?_, fun x hx v hv => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact ⟨b1.le, b2.le⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    rw [hval α hα x hx _ ⟨b1.le, b2.le⟩, hval α hα x hx v hv]
    exact ENNReal.ofReal_le_ofReal (hmin x _ _ v (hα _) (hα _) (lt_of_lt_of_le (hμpos x) hv.1))
  · have hterm : ∀ x ∈ univ.erase xstar,
        rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = ENNReal.ofReal (Pp x / Qq x) := by
      intro x hx
      have hx' := ne_of_mem_erase hx
      obtain ⟨b1, _⟩ := hVbt x hx' (α xstar) (α x) (hα _) (hα _)
      have hv' : 0 < u x := (hμpos x).trans b1
      rw [hrate xstar _ _ (hμpos _) hv', hrate x _ _ (hμpos _) hv',
        ENNReal.ofReal_div_of_pos (hQ x hx')]
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hP x (ne_of_mem_erase hx)) (hQ x (ne_of_mem_erase hx)).le), hsum,
      ENNReal.ofReal_one]


