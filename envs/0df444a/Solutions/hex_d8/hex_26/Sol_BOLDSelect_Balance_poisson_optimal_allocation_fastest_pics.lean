-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_optimal_allocation_fastest_pics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:22:42.769408+00:00
-- url     : https://prove2.me/submissions/29e0a79d-1df6-4f5d-8b16-9bad0dda27d0

import Theorems.hex_a4.hex_7c.Thm_BOLDSelect_Balance_poisson_pics_rate
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma pq_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_min (A B l1 l2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hv : 0 < v) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    A * (U * Real.log (U / l1) - U + l1) + B * (U * Real.log (U / l2) - U + l2) ≤
      A * (v * Real.log (v / l1) - v + l1) + B * (v * Real.log (v / l2) - v + l2) := by
  set L := (A * Real.log l1 + B * Real.log l2) / (A + B) with hL
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log l1 + B * Real.log l2 := by
    rw [hL]; field_simp
  have hψ := pq_psi_nonneg v U hv hU0
  rw [Real.log_div hv.ne' hU0.ne', hlogU] at hψ
  rw [Real.log_div hU0.ne' h1.ne', Real.log_div hU0.ne' h2.ne', Real.log_div hv.ne' h1.ne',
    Real.log_div hv.ne' h2.ne', hlogU]
  have e : (A * (v * (Real.log v - Real.log l1) - v + l1) +
      B * (v * (Real.log v - Real.log l2) - v + l2)) -
      (A * (U * (L - Real.log l1) - U + l1) + B * (U * (L - Real.log l2) - U + l2)) =
      (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination (v - U) * key
  nlinarith [mul_nonneg (add_pos hA hB).le hψ]

lemma pq_between (A B l1 l2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hlt : l2 < l1) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    l2 < U ∧ U < l1 := by
  have hlog := Real.log_lt_log h2 hlt
  rw [hU]
  constructor
  · have : Real.log l2 < (A * Real.log l1 + B * Real.log l2) / (A + B) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_log h2).symm.trans_lt (Real.exp_lt_exp.2 this)
  · have : (A * Real.log l1 + B * Real.log l2) / (A + B) < Real.log l1 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_lt_exp.2 this).trans_eq (Real.exp_log h1)

lemma pq_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _

lemma pq_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (γ : Fin M → ℝ)
    (hγ : ∀ x, 0 < γ x) (v : ℝ) (hv : 0 < v) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (lam w) =
      ENNReal.ofReal (γ xstar * (v * Real.log (v / lam xstar) - v + lam xstar) +
        γ w * (v * Real.log (v / lam w) - v + lam w)) := by
  have h1 := pq_psi_nonneg v _ hv (hlam xstar)
  have h2 := pq_psi_nonneg v _ hv (hlam w)
  have := hγ xstar; have := hγ w
  rw [pq_rate Fam hFam xstar v _ (hlam _) hv, pq_rate Fam hFam w v _ (hlam _) hv,
    ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma pq_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (hw : lam w < lam xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (U : ℝ)
    (hU : U = Real.exp ((γ xstar * Real.log (lam xstar) + γ w * Real.log (lam w)) /
      (γ xstar + γ w))) :
    (⨅ v ∈ Icc (lam w) (lam xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (lam w)) =
      ENNReal.ofReal (γ xstar * (U * Real.log (U / lam xstar) - U + lam xstar) +
        γ w * (U * Real.log (U / lam w) - U + lam w)) := by
  obtain ⟨b1, b2⟩ := pq_between _ _ _ _ U (hγ xstar) (hγ w) (hlam xstar) (hlam w) hw hU
  have hU0 : 0 < U := (hlam w).trans b1
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [pq_val Fam hFam lam hlam xstar w γ hγ U hU0]
  · refine le_iInf₂ fun v hv => ?_
    have hv0 : 0 < v := lt_of_lt_of_le (hlam w) hv.1
    rw [pq_val Fam hFam lam hlam xstar w γ hγ v hv0]
    exact ENNReal.ofReal_le_ofReal
      (pq_min _ _ _ _ v U (hγ xstar) (hγ w) (hlam xstar) (hlam w) hv0 hU)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hF : ∀ x, F x = (poissonMeasure (lam x).toNNReal).map (Nat.cast : ℕ → ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → lam x < lam xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = Real.exp ((γ xstar * Real.log (lam xstar) + γ x * Real.log (lam x)) /
      (γ xstar + γ x)))
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      (U q x * Real.log (U q x / lam xstar) - U q x + lam xstar) /
        (U q x * Real.log (U q x / lam x) - U q x + lam x) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * (U q y * Real.log (U q y / lam xstar) - U q y + lam xstar) +
          q y * (U q y * Real.log (U q y / lam y) - U q y + lam y) =
        q xstar * (U q z * Real.log (U q z / lam xstar) - U q z + lam xstar) +
          q z * (U q z * Real.log (U q z / lam z) - U q z + lam z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / lam xstar) - U γ x + lam xstar) +
        γ x * (U γ x * Real.log (U γ x / lam x) - U γ x + lam x))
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
    exact poisson_pics_rate P F W hW lam hlam hF xstar hne
      (fun x hx => (hxstar x hx).le) L γ hγ hL (U γ)
      (fun x => by rw [hU]; exact Real.exp_pos _)
      (fun x _ => by
        have h0 : γ xstar + γ x ≠ 0 := by have := hγ xstar; have := hγ x; linarith
        rw [hU, Real.log_exp]; field_simp)
  refine ⟨hrate q hq N hN, hrate β hβ N' hN', ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  let Fam : Fin M → ℝ → Measure ℝ := fun _ θ =>
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ
  have hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ :=
    fun _ _ => rfl
  have hbt : ∀ w, w ≠ xstar → lam w < U q w ∧ U q w < lam xstar := fun w hw =>
    pq_between _ _ _ _ _ (hq xstar) (hq w) (hlam xstar) (hlam w) (hxstar w hw) (hU q w)
  have hmin : ∀ w, w ≠ xstar → ∀ v ∈ Icc (lam w) (lam xstar),
      ENNReal.ofReal (q xstar) * rateE Fam xstar (U q w) (lam xstar) +
        ENNReal.ofReal (q w) * rateE Fam w (U q w) (lam w) ≤
      ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (lam w) := by
    intro w hw v hv
    obtain ⟨b1, b2⟩ := hbt w hw
    have hv0 : 0 < v := lt_of_lt_of_le (hlam w) hv.1
    rw [pq_val Fam hFam lam hlam xstar w q hq _ ((hlam w).trans b1),
      pq_val Fam hFam lam hlam xstar w q hq v hv0]
    exact ENNReal.ofReal_le_ofReal
      (pq_min _ _ _ _ v _ (hq xstar) (hq w) (hlam xstar) (hlam w) hv0 (hU q w))

  have hpos : ∀ w, w ≠ xstar → 0 < rateE Fam w (U q w) (lam w) := by
    intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < U q w := (hlam w).trans b1
    rw [pq_rate Fam hFam w _ _ (hlam _) hU0, ENNReal.ofReal_pos]
    exact pq_psi_pos _ _ hU0 (hlam w) b1.ne'

  have hfin : ∀ w, w ≠ xstar → rateE Fam w (U q w) (lam w) ≠ ⊤ ∧ rateE Fam xstar (U q w) (lam xstar) ≠ ⊤ := by
    intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < U q w := (hlam w).trans b1
    rw [pq_rate Fam hFam w _ _ (hlam _) hU0, pq_rate Fam hFam xstar _ _ (hlam _) hU0]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

  have h5' : ∑ w ∈ Finset.univ.erase xstar, rateE Fam xstar (U q w) (lam xstar) / rateE Fam w (U q w) (lam w) = 1 := by
    have hterm : ∀ w ∈ Finset.univ.erase xstar,
        rateE Fam xstar (U q w) (lam xstar) / rateE Fam w (U q w) (lam w) =
        ENNReal.ofReal ((U q w * Real.log (U q w / lam xstar) - U q w + lam xstar) /
          (U q w * Real.log (U q w / lam w) - U q w + lam w)) := by
      intro w hw
      have hw' := Finset.ne_of_mem_erase hw
      obtain ⟨b1, _⟩ := hbt w hw'
      have hU0 : 0 < U q w := (hlam w).trans b1
      rw [pq_rate Fam hFam xstar _ _ (hlam _) hU0, pq_rate Fam hFam w _ _ (hlam _) hU0,
        ENNReal.ofReal_div_of_pos (pq_psi_pos _ _ hU0 (hlam w) b1.ne')]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg, h5, ENNReal.ofReal_one]
    intro w hw
    have hw' := Finset.ne_of_mem_erase hw
    obtain ⟨b1, _⟩ := hbt w hw'
    have hU0 : 0 < U q w := (hlam w).trans b1
    exact div_nonneg (pq_psi_nonneg _ _ hU0 (hlam xstar)) (pq_psi_nonneg _ _ hU0 (hlam w))

  have h6' : ∀ y z, y ≠ xstar → z ≠ xstar →
      (⨅ v ∈ Icc (lam y) (lam xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q y) * rateE Fam y v (lam y)) =
      (⨅ v ∈ Icc (lam z) (lam xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q z) * rateE Fam z v (lam z)) := by
    intro y z hy hz
    rw [pq_inf Fam hFam lam hlam xstar y (hxstar y hy) q hq (U q y) (hU q y),
      pq_inf Fam hFam lam hlam xstar z (hxstar z hz) q hq (U q z) (hU q z), h6 y z hy hz]

  refine le_ciInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := balance_conditions_optimal Fam lam xstar q (fun z => (hq z).le) hq1
    (U q) (fun w hw => ⟨(hbt w hw).1.le, (hbt w hw).2.le⟩) hmin hpos hfin h5' h6'
    β (fun z => (hβ z).le) hβ1 x.1 x.2
  refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
  rw [pq_inf Fam hFam lam hlam xstar y (hxstar y hy) β hβ (U β y) (hU β y),
    pq_inf Fam hFam lam hlam xstar x.1 (hxstar x.1 x.2) q hq (U q x.1) (hU q x.1)] at hle
  have hU0 : 0 < U q x.1 := (hlam x.1).trans (hbt x.1 x.2).1
  have h1 := pq_psi_nonneg _ _ hU0 (hlam xstar)
  have h2 := pq_psi_nonneg _ _ hU0 (hlam x.1)
  have := hq xstar; have := hq x.1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle


