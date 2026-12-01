-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_optimal_individual_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:23:46.959659+00:00
-- url     : https://prove2.me/submissions/ef0dedb5-efcf-4c50-aae0-e76ce8202661

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma
import Theorems.hex_a8.hex_20.Thm_BOLDSelect_Balance_optimal_individual_balance_of_strictMono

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

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α y) * rateE Fam y v (μ y)) := by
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
  -- the three structural properties
  have hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w := by
    intro γ γ' w _ h1 h2; simp only [hG, h1, h2]
  have hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w := by
    intro γ γ' w hw h0 ha ht htt
    simp only [hG, h0]
    set a := γ xstar; set t := γ w; set t' := γ' w
    have ht' : 0 < t' := ht.trans htt
    obtain ⟨b1, b2⟩ := hVbt w hw a t' ha ht'
    have hv' : 0 < V w a t' := (hμpos w).trans b1
    refine lt_of_le_of_lt (hmin w a t _ ha ht hv') ?_
    have hs : 0 < V w a t' / μ w - 1 - Real.log (V w a t' / μ w) := by
      have hne : V w a t' / μ w ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq (hμpos w).ne']; exact b1.ne'
      have := Real.log_lt_sub_one_of_pos (div_pos hv' (hμpos w)) hne
      linarith
    have := hk w
    simp only [hF]
    nlinarith [mul_pos (mul_pos (sub_pos.2 htt) (hk w)) hs]
  have hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w) := by
    intro γ hγ w hw
    have hfun : (fun t => G (Function.update γ w t) w) =
        fun t => F w (γ xstar) t (V w (γ xstar) t) := by
      funext t; simp only [hG, Function.update_self, Function.update_of_ne (Ne.symm hw)]
    rw [hfun]
    have hd : (γ xstar * k xstar / μ xstar + γ w * k w / μ w) ≠ 0 := by
      have := hγ xstar; have := hγ w; have := hk xstar; have := hk w
      have := hμpos xstar; have := hμpos w; positivity
    have hVc : ContinuousAt (fun t => V w (γ xstar) t) (γ w) := by
      simp only [hV]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    have hv0 : 0 < V w (γ xstar) (γ w) := (hμpos w).trans b1
    have l1 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ xstar)) (γ w) :=
      (hVc.div_const _).log (div_pos hv0 (hμpos _)).ne'
    have l2 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ w)) (γ w) :=
      (hVc.div_const _).log (div_pos hv0 (hμpos _)).ne'
    simp only [hF]
    exact ((continuousAt_const.mul (((hVc.div_const _).sub continuousAt_const).sub l1)).add
      ((continuousAt_id.mul continuousAt_const).mul (((hVc.div_const _).sub continuousAt_const).sub l2)))
  intro x y hx hy
  have hopt' : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧
      ∀ x, x ≠ xstar → G β y ≤ G α x := by
    intro β hβ hβ1
    have hS : (univ.erase xstar).Nonempty := ⟨x, mem_erase.2 ⟨hx, mem_univ x⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt β hβ hβ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf β hβ y hy, hinf α hα x0 hx0n] at hle
    have hG0 : 0 ≤ G α x0 := hFnn _ _ _ _ (hα _).le (hα _).le
      ((hμpos x0).trans (hVbt x0 hx0n _ _ (hα _) (hα _)).1)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  rw [hinf α hα x hx, hinf α hα y hy,
    optimal_individual_balance_of_strictMono G xstar α hα hα1 hloc hmono hcont hopt' x y hx hy]


