-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_optimal_allocation_fastest_pics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:30:58.213079+00:00
-- url     : https://prove2.me/submissions/555934b4-3697-4766-8acd-154f4705a8eb

import Theorems.hex_18.hex_df.Thm_BOLDSelect_Balance_bernoulli_pics_rate
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bq_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bq_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part v t hv.1 ht.1
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part_lt v t hv.1 ht.1 hne
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bq_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma bq_min (A B p1 p2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hv : 0 < v ∧ v < 1) (hU : 0 < U ∧ U < 1)
    (hroot : (A + B) * Real.log (U / (1 - U)) =
      A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) :
    A * (U * Real.log (U / p1) + (1 - U) * Real.log ((1 - U) / (1 - p1))) +
        B * (U * Real.log (U / p2) + (1 - U) * Real.log ((1 - U) / (1 - p2))) ≤
      A * (v * Real.log (v / p1) + (1 - v) * Real.log ((1 - v) / (1 - p1))) +
        B * (v * Real.log (v / p2) + (1 - v) * Real.log ((1 - v) / (1 - p2))) := by
  have hK := bq_K_nonneg v U hv hU
  have q1 : 0 < 1 - p1 := by linarith [h1.2]
  have q2 : 0 < 1 - p2 := by linarith [h2.2]
  have qv : 0 < 1 - v := by linarith [hv.2]
  have qU : 0 < 1 - U := by linarith [hU.2]
  rw [Real.log_div hU.1.ne' qU.ne', Real.log_div h1.1.ne' q1.ne',
    Real.log_div h2.1.ne' q2.ne'] at hroot
  rw [Real.log_div hv.1.ne' hU.1.ne', Real.log_div qv.ne' qU.ne'] at hK
  rw [Real.log_div hU.1.ne' h1.1.ne', Real.log_div hU.1.ne' h2.1.ne',
    Real.log_div qU.ne' q1.ne', Real.log_div qU.ne' q2.ne',
    Real.log_div hv.1.ne' h1.1.ne', Real.log_div hv.1.ne' h2.1.ne',
    Real.log_div qv.ne' q1.ne', Real.log_div qv.ne' q2.ne']
  have e : (A * (v * (Real.log v - Real.log p1) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p1))) +
        B * (v * (Real.log v - Real.log p2) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p2)))) -
      (A * (U * (Real.log U - Real.log p1) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p1))) +
        B * (U * (Real.log U - Real.log p2) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p2)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * hroot
  nlinarith [mul_nonneg (add_pos hA hB).le hK]

lemma bq_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

lemma bq_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (γ : Fin M → ℝ)
    (hγ : ∀ x, 0 < γ x) (v : ℝ) (hv : 0 < v ∧ v < 1) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w) =
      ENNReal.ofReal (γ xstar * (v * Real.log (v / p xstar) + (1 - v) * Real.log ((1 - v) / (1 - p xstar))) +
        γ w * (v * Real.log (v / p w) + (1 - v) * Real.log ((1 - v) / (1 - p w)))) := by
  have h1 := bq_K_nonneg v _ hv (hp xstar)
  have h2 := bq_K_nonneg v _ hv (hp w)
  have := hγ xstar; have := hγ w
  rw [bq_rate Fam hFam xstar v _ hv (hp _), bq_rate Fam hFam w v _ hv (hp _),
    ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma bq_between (A B p1 p2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hlt : p2 < p1)
    (hU : U = (1 + Real.exp (-((A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) /
      (A + B))))⁻¹) :
    (0 < U ∧ U < 1) ∧ p2 < U ∧ U < p1 := by
  obtain ⟨hU01, hlog⟩ := bq_logit _ U hU
  refine ⟨hU01, ?_, ?_⟩
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ h2 hU01
    rw [hlog, lt_div_iff₀ (by linarith)]; nlinarith
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ hU01 h1
    rw [hlog, div_lt_iff₀ (by linarith)]; nlinarith

lemma bq_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (U : ℝ)
    (hU : U = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹) :
    (⨅ v ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w)) =
      ENNReal.ofReal (γ xstar * (U * Real.log (U / p xstar) + (1 - U) * Real.log ((1 - U) / (1 - p xstar))) +
        γ w * (U * Real.log (U / p w) + (1 - U) * Real.log ((1 - U) / (1 - p w)))) := by
  obtain ⟨hU01, b1, b2⟩ :=
    bq_between _ _ _ _ U (hγ xstar) (hγ w) (hp xstar) (hp w) hw hU
  have hroot : (γ xstar + γ w) * Real.log (U / (1 - U)) =
      γ xstar * Real.log (p xstar / (1 - p xstar)) + γ w * Real.log (p w / (1 - p w)) := by
    rw [(bq_logit _ U hU).2]
    have : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; linarith
    field_simp
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [bq_val Fam hFam p hp xstar w γ hγ U hU01]
  · refine le_iInf₂ fun v hv => ?_
    have hv01 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
    rw [bq_val Fam hFam p hp xstar w γ hγ v hv01]
    exact ENNReal.ofReal_le_ofReal
      (bq_min _ _ _ _ v U (hγ xstar) (hγ w) (hp xstar) (hp w) hv01 hU01 hroot)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (hF : ∀ x, F x = ENNReal.ofReal (1 - p x) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (p x) • Measure.dirac (1 : ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → p x < p xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ x * Real.log (p x / (1 - p x))) / (γ xstar + γ x))))⁻¹)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      (U q x * Real.log (U q x / p xstar) + (1 - U q x) * Real.log ((1 - U q x) / (1 - p xstar))) /
        (U q x * Real.log (U q x / p x) + (1 - U q x) * Real.log ((1 - U q x) / (1 - p x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * (U q y * Real.log (U q y / p xstar) +
          (1 - U q y) * Real.log ((1 - U q y) / (1 - p xstar))) +
        q y * (U q y * Real.log (U q y / p y) + (1 - U q y) * Real.log ((1 - U q y) / (1 - p y))) =
      q xstar * (U q z * Real.log (U q z / p xstar) +
          (1 - U q z) * Real.log ((1 - U q z) / (1 - p xstar))) +
        q z * (U q z * Real.log (U q z / p z) + (1 - U q z) * Real.log ((1 - U q z) / (1 - p z))))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / p xstar) +
          (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p xstar))) +
        γ x * (U γ x * Real.log (U γ x / p x) + (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p x))))
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q)) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N' xstar n), W xstar j ω) / N' xstar n ≤
          (∑ j ∈ Finset.range (N' x n), W x j ω) / N' x n}) / n) atTop (𝓝 (E β)) ∧
    E β ≤ E q := by
  intro E
  have hrate : ∀ (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (L : Fin M → ℕ → ℕ)
      (hL : ∀ x, Tendsto (fun n : ℕ => (L x n : ℝ) / n) atTop (𝓝 (γ x))),
      Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (L xstar n), W xstar j ω) / L xstar n ≤
          (∑ j ∈ Finset.range (L x n), W x j ω) / L x n}) / n) atTop (𝓝 (E γ)) := by
    intro γ hγ L hL
    exact bernoulli_pics_rate P F W hW p hp hF xstar hne
      (fun x hx => (hxstar x hx).le) L γ hγ hL (U γ)
      (fun x => (bq_logit _ _ (hU γ x)).1)
      (fun x _ => by
        rw [(bq_logit _ _ (hU γ x)).2]
        have h0 : γ xstar + γ x ≠ 0 := by have := hγ xstar; have := hγ x; linarith
        field_simp)
  refine ⟨hrate q hq N hN, hrate β hβ N' hN', ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  let Fam : Fin M → ℝ → Measure ℝ := fun _ θ =>
    ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)
  have hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ) := fun _ _ => rfl
  have hbt : ∀ w, w ≠ xstar → (0 < U q w ∧ U q w < 1) ∧ p w < U q w ∧ U q w < p xstar :=
    fun w hw => bq_between _ _ _ _ _ (hq xstar) (hq w) (hp xstar) (hp w) (hxstar w hw) (hU q w)
  have hrootq : ∀ w, (q xstar + q w) * Real.log (U q w / (1 - U q w)) =
      q xstar * Real.log (p xstar / (1 - p xstar)) + q w * Real.log (p w / (1 - p w)) := by
    intro w
    rw [(bq_logit _ _ (hU q w)).2]
    have : q xstar + q w ≠ 0 := by have := hq xstar; have := hq w; linarith
    field_simp
  have hmin : ∀ w, w ≠ xstar → ∀ v ∈ Icc (p w) (p xstar),
      ENNReal.ofReal (q xstar) * rateE Fam xstar (U q w) (p xstar) +
        ENNReal.ofReal (q w) * rateE Fam w (U q w) (p w) ≤
      ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (p w) := by
    intro w hw v hv
    have hv01 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
    rw [bq_val Fam hFam p hp xstar w q hq _ (hbt w hw).1, bq_val Fam hFam p hp xstar w q hq v hv01]
    exact ENNReal.ofReal_le_ofReal
      (bq_min _ _ _ _ v _ (hq xstar) (hq w) (hp xstar) (hp w) hv01 (hbt w hw).1 (hrootq w))
  have hpos : ∀ w, w ≠ xstar → 0 < rateE Fam w (U q w) (p w) := by
    intro w hw
    rw [bq_rate Fam hFam w _ _ (hbt w hw).1 (hp w), ENNReal.ofReal_pos]
    exact bq_K_pos _ _ (hbt w hw).1 (hp w) (hbt w hw).2.1.ne'
  have hfin : ∀ w, w ≠ xstar →
      rateE Fam w (U q w) (p w) ≠ ⊤ ∧ rateE Fam xstar (U q w) (p xstar) ≠ ⊤ := by
    intro w hw
    rw [bq_rate Fam hFam w _ _ (hbt w hw).1 (hp w), bq_rate Fam hFam xstar _ _ (hbt w hw).1 (hp _)]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have h5' : ∑ w ∈ Finset.univ.erase xstar,
      rateE Fam xstar (U q w) (p xstar) / rateE Fam w (U q w) (p w) = 1 := by
    have hterm : ∀ w ∈ Finset.univ.erase xstar,
        rateE Fam xstar (U q w) (p xstar) / rateE Fam w (U q w) (p w) =
        ENNReal.ofReal ((U q w * Real.log (U q w / p xstar) +
            (1 - U q w) * Real.log ((1 - U q w) / (1 - p xstar))) /
          (U q w * Real.log (U q w / p w) + (1 - U q w) * Real.log ((1 - U q w) / (1 - p w)))) := by
      intro w hw
      have hw' := Finset.ne_of_mem_erase hw
      rw [bq_rate Fam hFam xstar _ _ (hbt w hw').1 (hp _), bq_rate Fam hFam w _ _ (hbt w hw').1 (hp w),
        ENNReal.ofReal_div_of_pos (bq_K_pos _ _ (hbt w hw').1 (hp w) (hbt w hw').2.1.ne')]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg, h5, ENNReal.ofReal_one]
    intro w hw
    have hw' := Finset.ne_of_mem_erase hw
    exact div_nonneg (bq_K_nonneg _ _ (hbt w hw').1 (hp xstar)) (bq_K_nonneg _ _ (hbt w hw').1 (hp w))
  have h6' : ∀ y z, y ≠ xstar → z ≠ xstar →
      (⨅ v ∈ Icc (p y) (p xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q y) * rateE Fam y v (p y)) =
      (⨅ v ∈ Icc (p z) (p xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q z) * rateE Fam z v (p z)) := by
    intro y z hy hz
    rw [bq_inf Fam hFam p hp xstar y (hxstar y hy) q hq (U q y) (hU q y),
      bq_inf Fam hFam p hp xstar z (hxstar z hz) q hq (U q z) (hU q z), h6 y z hy hz]
  refine le_ciInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := balance_conditions_optimal Fam p xstar q (fun z => (hq z).le) hq1
    (U q) (fun w hw => ⟨(hbt w hw).2.1.le, (hbt w hw).2.2.le⟩) hmin hpos hfin h5' h6'
    β (fun z => (hβ z).le) hβ1 x.1 x.2
  refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
  rw [bq_inf Fam hFam p hp xstar y (hxstar y hy) β hβ (U β y) (hU β y),
    bq_inf Fam hFam p hp xstar x.1 (hxstar x.1 x.2) q hq (U q x.1) (hU q x.1)] at hle
  have h1 := bq_K_nonneg _ _ (hbt x.1 x.2).1 (hp xstar)
  have h2 := bq_K_nonneg _ _ (hbt x.1 x.2).1 (hp x.1)
  have := hq xstar; have := hq x.1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle


