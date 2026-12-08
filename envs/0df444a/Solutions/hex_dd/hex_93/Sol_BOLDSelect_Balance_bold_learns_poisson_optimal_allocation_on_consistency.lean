-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_poisson_optimal_allocation_on_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:03:37.569152+00:00
-- url     : https://prove2.me/submissions/82dfc910-38fc-41be-9164-093e4124b8c4

import Theorems.hex_57.hex_dd.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_poisson_ae
import Theorems.hex_f5.hex_56.Thm_BOLDSelect_Balance_bold_same_order_poisson_ae
import Theorems.hex_b5.hex_e2.Thm_BOLDSelect_Balance_balanceSum_poisson
import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_bf.hex_df.Thm_BOLDSelect_Balance_proportions_converge_of_limit_conditions
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_30.hex_52.Thm_BOLDSelect_Balance_poisson_optimal_allocation_unique
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma px_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma px_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (px_hasSum r γ).summable,
    (px_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma px_int (r : ℝ≥0) (γ : ℝ) :
    Integrable (fun w => Real.exp (γ * id w)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [px_lintegral]; exact ENNReal.ofReal_lt_top

lemma px_cgf (r : ℝ≥0) :
    cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = fun γ => (r : ℝ) * (Real.exp γ - 1) := by
  funext γ
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (px_int r γ) hnn
  simp only [id] at h
  rw [px_lintegral] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_exp]

lemma px_deriv (r : ℝ≥0) (γ : ℝ) :
    deriv (cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) γ = (r : ℝ) * Real.exp γ := by
  rw [px_cgf r]
  have h := ((Real.hasDerivAt_exp γ).sub_const 1).const_mul (r : ℝ)
  exact h.deriv

lemma px_interior (r : ℝ≥0) :
    interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) = Set.univ := by
  have : integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact px_int r l
  rw [this, interior_univ]

lemma pa_mean (r : ℝ≥0) :
    Integrable id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) ∧
      ∫ t, t ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = r := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) := by
    rw [px_interior]; trivial
  refine ⟨integrable_of_mem_interior_integrableExpSet h0, ?_⟩
  have h := deriv_cgf_zero h0
  rw [px_deriv, Real.exp_zero, mul_one] at h
  have hp : IsProbabilityMeasure ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [probReal_univ, div_one] at h
  exact h.symm



open BOLDSelect.Balance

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


noncomputable def poU {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  Real.exp ((p xstar * Real.log (θ xstar) + p x * Real.log (θ x)) / (p xstar + p x))

noncomputable def poPsi (v θ : ℝ) : ℝ := v * Real.log (v / θ) - v + θ

noncomputable def poC0 {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) : ℝ :=
  ∑ x ∈ univ.erase xstar, poPsi (poU xstar p θ x) (θ xstar) / poPsi (poU xstar p θ x) (θ x)

noncomputable def poGam {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  p xstar * poPsi (poU xstar p θ x) (θ xstar) + p x * poPsi (poU xstar p θ x) (θ x)

lemma poU_between {M : ℕ} (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar) (hθ2 : 0 < θ x) (hlt : θ x < θ xstar) :
    θ x < poU xstar p θ x ∧ poU xstar p θ x < θ xstar :=
  pq_between _ _ _ _ _ hp1 hp2 hθ1 hθ2 hlt rfl

lemma poGam_pos {M : ℕ} (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar) (hθ2 : 0 < θ x) (hlt : θ x < θ xstar) :
    0 < poGam xstar p θ x := by
  obtain ⟨b1, _⟩ := poU_between xstar x p θ hp1 hp2 hθ1 hθ2 hlt
  have hU0 : 0 < poU xstar p θ x := hθ2.trans b1
  have h1 := pq_psi_nonneg _ _ hU0 hθ1
  have h2 := pq_psi_pos _ _ hU0 hθ2 b1.ne'
  unfold poGam poPsi
  nlinarith [mul_pos hp2 h2, mul_nonneg hp1.le h1]

lemma poU_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : poU xstar (fun y => N y / n) θ x = poU xstar N θ x := by
  unfold poU
  congr 1
  have e1 : N xstar / n * Real.log (θ xstar) + N x / n * Real.log (θ x) =
      (N xstar * Real.log (θ xstar) + N x * Real.log (θ x)) / n := by ring
  have e2 : N xstar / n + N x / n = (N xstar + N x) / n := by ring
  rw [e1, e2, div_div_div_cancel_right₀ hn.ne']

lemma poGam_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : poGam xstar N θ x = n * poGam xstar (fun y => N y / n) θ x := by
  unfold poGam
  rw [poU_hom xstar N θ n hn x]
  field_simp

lemma poC0_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n) :
    poC0 xstar (fun y => N y / n) θ = poC0 xstar N θ := by
  unfold poC0
  refine sum_congr rfl fun x _ => ?_
  rw [poU_hom xstar N θ n hn x]

lemma poU_contAt {M : ℕ} (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => poU xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold poU
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  have c2 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) := fun y =>
    (continuous_apply y).comp continuous_snd
  have hD : q xstar + q x ≠ 0 := by have := hq xstar; have := hq x; positivity
  apply ContinuousAt.rexp
  apply ContinuousAt.div
  · apply ContinuousAt.add
    · exact (c1 xstar).continuousAt.mul ((c2 xstar).continuousAt.log (hμ xstar).ne')
    · exact (c1 x).continuousAt.mul ((c2 x).continuousAt.log (hμ x).ne')
  · exact ((c1 xstar).add (c1 x)).continuousAt
  · exact hD

lemma poPsi_contAt {M : ℕ} (xstar x y : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      poPsi (poU xstar pθ.1 pθ.2 x) (pθ.2 y)) (q, μ) := by
  unfold poPsi
  have c2 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) := fun y =>
    (continuous_apply y).comp continuous_snd
  have hUc := poU_contAt xstar x q μ hq hμ
  have hU0 : 0 < poU xstar q μ x := Real.exp_pos _
  have hr : ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      poU xstar pθ.1 pθ.2 x / pθ.2 y) (q, μ) := hUc.div (c2 y).continuousAt (hμ y).ne'
  exact ((hUc.mul (hr.log (div_pos hU0 (hμ y)).ne')).sub hUc).add (c2 y).continuousAt

lemma poC0_contAt {M : ℕ} (xstar : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) (hlt : ∀ x, x ≠ xstar → μ x < μ xstar) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => poC0 xstar pθ.1 pθ.2) (q, μ) := by
  unfold poC0
  refine tendsto_finsetSum _ fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, _⟩ := poU_between xstar x q μ (hq _) (hq _) (hμ _) (hμ _) (hlt x hx')
  have hU0 : 0 < poU xstar q μ x := (hμ x).trans b1
  have hden : poPsi (poU xstar q μ x) (μ x) ≠ 0 := (pq_psi_pos _ _ hU0 (hμ x) b1.ne').ne'
  exact ((poPsi_contAt xstar x xstar q μ hq hμ).div (poPsi_contAt xstar x x q μ hq hμ) hden).tendsto

lemma poGam_contAt {M : ℕ} (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => poGam xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold poGam
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  exact ((c1 xstar).continuousAt.mul (poPsi_contAt xstar x xstar q μ hq hμ)).add
    ((c1 x).continuousAt.mul (poPsi_contAt xstar x x q μ hq hμ))

/-- same-order sample sizes give a uniform lower bound on the sampling proportions -/
lemma alloc_lower {M : ℕ} (N : ℕ → Fin M → ℕ) (hsum : ∀ n, ∑ x, N n x = n)
    (hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x)
    (hord : ∀ x y, limsup (fun n => (N n x : ℝ≥0∞) / (N n y : ℝ≥0∞)) atTop < ⊤) :
    ∃ c : Fin M → ℝ, (∀ x, 0 < c x) ∧ ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x := by
  have hC : ∀ y x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (N n y : ℝ) ≤ C * N n x := by
    intro y x
    obtain ⟨b, hb1, hb2⟩ := exists_between (hord y x)
    have hev : ∀ᶠ n in atTop, (N n y : ℝ≥0∞) / (N n x : ℝ≥0∞) < b :=
      eventually_lt_of_limsup_lt hb1
    refine ⟨b.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hev, hpos] with n hn hn1
    have hx0 : (N n x : ℝ≥0∞) ≠ 0 := by
      have := hn1 x; exact_mod_cast (by omega : N n x ≠ 0)
    have h1 : (N n y : ℝ≥0∞) < b * N n x :=
      (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl (ENNReal.natCast_ne_top _))).1 hn
    have h2 : (N n y : ℝ≥0∞) ≤ ENNReal.ofReal (b.toReal * N n x) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb2.ne,
        ENNReal.ofReal_natCast]
      exact h1.le
    have h3 := (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _)
      (by positivity)).1 h2
    simpa using h3
  choose C hC0 hCev using hC
  refine ⟨fun x => 1 / (∑ y, C y x + 1), fun x => by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    positivity, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ y x, (N n y : ℝ) ≤ C y x * N n x := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro x; exact hCev y x
  filter_upwards [hall] with n hn x
  have hK : 0 < ∑ y, C y x + 1 := by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    linarith
  have hn' : (n : ℝ) ≤ (∑ y, C y x + 1) * N n x := by
    have e : (n : ℝ) = ∑ y, (N n y : ℝ) := by exact_mod_cast (hsum n).symm
    rw [e, add_mul, one_mul, sum_mul]
    have := sum_le_sum fun y (_ : y ∈ Finset.univ) => hn y x
    have h0 : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    linarith
  rw [one_div, inv_mul_le_iff₀ hK]
  linarith


lemma po_balanceSum_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (xstar : Fin M) (hN : ∀ x, 0 < N x)
    (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    balanceSum Fam N θ xstar = ENNReal.ofReal (poC0 xstar (fun x => (N x : ℝ)) θ) := by
  have hNr : ∀ x, 0 < (N x : ℝ) := fun x => by exact_mod_cast hN x
  rw [balanceSum_poisson Fam hFam N θ hθ xstar (fun x _ => by have := hN x; omega)
    (fun x => poU xstar (fun y => (N y : ℝ)) θ x) (fun x => rfl)]
  unfold poC0
  have hterm : ∀ x ∈ univ.erase xstar,
      ENNReal.ofReal (poU xstar (fun y => (N y : ℝ)) θ x *
          Real.log (poU xstar (fun y => (N y : ℝ)) θ x / θ xstar) -
        poU xstar (fun y => (N y : ℝ)) θ x + θ xstar) /
      ENNReal.ofReal (poU xstar (fun y => (N y : ℝ)) θ x *
          Real.log (poU xstar (fun y => (N y : ℝ)) θ x / θ x) -
        poU xstar (fun y => (N y : ℝ)) θ x + θ x) =
      ENNReal.ofReal (poPsi (poU xstar (fun y => (N y : ℝ)) θ x) (θ xstar) /
        poPsi (poU xstar (fun y => (N y : ℝ)) θ x) (θ x)) := by
    intro x hx
    have hx' := ne_of_mem_erase hx
    obtain ⟨b1, _⟩ := poU_between xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _) (hθ _)
      (hlt x hx')
    have hU0 := (hθ x).trans b1
    simp only [poPsi]
    rw [ENNReal.ofReal_div_of_pos (pq_psi_pos _ _ hU0 (hθ x) b1.ne')]
  rw [sum_congr rfl hterm, ENNReal.ofReal_sum_of_nonneg]
  intro x hx
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, _⟩ := poU_between xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _) (hθ _)
    (hlt x hx')
  have hU0 := (hθ x).trans b1
  exact div_nonneg (pq_psi_nonneg _ _ hU0 (hθ xstar)) (pq_psi_nonneg _ _ hU0 (hθ x))

lemma po_gammaRate_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (xstar y : Fin M) (hN : ∀ x, 0 < N x) :
    gammaRate Fam N θ xstar y = ENNReal.ofReal (poGam xstar (fun x => (N x : ℝ)) θ y) := by
  rw [(gammaRate_poisson Fam hFam N θ xstar y (hθ _) (hθ _) (by have := hN xstar; omega)
    (poU xstar (fun x => (N x : ℝ)) θ y) rfl).2]
  congr 1
  set U := poU xstar (fun x => (N x : ℝ)) θ y with hU
  have hNr : ∀ x, 0 < (N x : ℝ) := fun x => by exact_mod_cast hN x
  have hU0 : 0 < U := Real.exp_pos _
  have hlogU : Real.log U = ((N xstar : ℝ) * Real.log (θ xstar) + (N y : ℝ) * Real.log (θ y)) /
      ((N xstar : ℝ) + (N y : ℝ)) := by rw [hU]; unfold poU; rw [Real.log_exp]
  have key : ((N xstar : ℝ) + (N y : ℝ)) * Real.log U =
      (N xstar : ℝ) * Real.log (θ xstar) + (N y : ℝ) * Real.log (θ y) := by
    rw [hlogU]; field_simp [(add_pos (hNr xstar) (hNr y)).ne']
  unfold poGam poPsi
  rw [← hU, Real.log_div hU0.ne' (hθ xstar).ne', Real.log_div hU0.ne' (hθ y).ne']
  linear_combination (-U) * key

/-- the conditions used along a path -/
noncomputable def poC {M : ℕ} (xstar : Fin M) :
    Option (Fin M × Fin M) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ
  | none => fun p θ => poC0 xstar p θ
  | some yz => fun p θ => if yz.1 ≠ xstar ∧ yz.2 ≠ xstar then
      poGam xstar p θ yz.1 / poGam xstar p θ yz.2 else 1

lemma poC0_nonneg {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ)
    (hp : ∀ x, 0 < p x) (hθ : ∀ x, 0 < θ x) (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    0 ≤ poC0 xstar p θ := by
  unfold poC0
  refine sum_nonneg fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, _⟩ := poU_between xstar x p θ (hp _) (hp _) (hθ _) (hθ _) (hlt x hx')
  have hU0 := (hθ x).trans b1
  exact div_nonneg (pq_psi_nonneg _ _ hU0 (hθ xstar)) (pq_psi_nonneg _ _ hU0 (hθ x))

/-- along a path: BOLD's limits force the proportions to converge -/
lemma po_path {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (hsum : ∀ n, ∑ x, N n x = n)
    (c : Fin M → ℝ) (hc : ∀ x, 0 < c x) (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (h1 : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (h2 : ∀ y z : Fin M, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1))
    (huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, poC xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, poC xstar j β μ = 1) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, poC xstar j α μ = 1) ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by
  have hev : ∀ᶠ n in atTop, 0 < n ∧ (∀ x, 0 < N n x) ∧ (∀ x, 0 < θ n x) ∧
      (∀ x, x ≠ xstar → θ n x < θ n xstar) := by
    have e1 : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
    have e3 : ∀ᶠ n in atTop, ∀ x, 0 < θ n x := by
      rw [eventually_all]; intro x; exact (hθ x).eventually (lt_mem_nhds (hμpos x))
    have e4 : ∀ᶠ n in atTop, ∀ x, x ≠ xstar → θ n x < θ n xstar := by
      rw [eventually_all]; intro x
      by_cases hx : x = xstar
      · exact Eventually.of_forall fun n h => absurd hx h
      · have := ((hθ xstar).sub (hθ x)).eventually (lt_mem_nhds (sub_pos.2 (hxstar x hx)))
        filter_upwards [this] with n hn _
        linarith
    filter_upwards [e1, hlow, e3, e4] with n hn hl h3 h4
    refine ⟨hn, fun x => ?_, h3, h4⟩
    have : (0 : ℝ) < N n x := lt_of_lt_of_le (mul_pos (hc x) (by exact_mod_cast hn)) (hl x)
    exact_mod_cast this
  refine proportions_converge_of_limit_conditions N θ μ hsum c hc hlow hθ (poC xstar) ?_ ?_ huniq
  · intro j
    cases j with
    | none =>
      have ht : Tendsto (fun n => (balanceSum Fam (N n) (θ n) xstar).toReal) atTop (𝓝 1) := by
        have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
        rw [ENNReal.toReal_one] at this; exact this
      refine ht.congr' (hev.mono fun n hn => ?_)
      obtain ⟨hn0, hN, hθn, hlt⟩ := hn
      have hNr : ∀ x, 0 < (N n x : ℝ) := fun x => by exact_mod_cast hN x
      show (balanceSum Fam (N n) (θ n) xstar).toReal = poC0 xstar (fun x => (N n x : ℝ) / n) (θ n)
      rw [po_balanceSum_eq Fam hFam (N n) (θ n) hθn xstar hN hlt,
        ENNReal.toReal_ofReal (poC0_nonneg xstar _ _ hNr hθn hlt),
        poC0_hom xstar (fun x => (N n x : ℝ)) (θ n) n (by exact_mod_cast hn0)]
    | some yz =>
      obtain ⟨y, z⟩ := yz
      by_cases h : y ≠ xstar ∧ z ≠ xstar
      · have ht : Tendsto (fun n => (gammaRate Fam (N n) (θ n) xstar y /
            gammaRate Fam (N n) (θ n) xstar z).toReal) atTop (𝓝 1) := by
          have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (h2 y z h.1 h.2)
          rw [ENNReal.toReal_one] at this; exact this
        refine ht.congr' (hev.mono fun n hn => ?_)
        obtain ⟨hn0, hN, hθn, hlt⟩ := hn
        have hNr : ∀ x, 0 < (N n x : ℝ) := fun x => by exact_mod_cast hN x
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hpos : ∀ w, w ≠ xstar → 0 < poGam xstar (fun x => (N n x : ℝ)) (θ n) w :=
          fun w hw => poGam_pos xstar w _ _ (hNr _) (hNr _) (hθn _) (hθn _) (hlt w hw)
        show _ = (if y ≠ xstar ∧ z ≠ xstar then
          poGam xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            poGam xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)
        rw [if_pos h, po_gammaRate_eq Fam hFam (N n) (θ n) hθn xstar y hN,
          po_gammaRate_eq Fam hFam (N n) (θ n) hθn xstar z hN,
          ← ENNReal.ofReal_div_of_pos (hpos z h.2),
          ENNReal.toReal_ofReal (div_nonneg (hpos y h.1).le (hpos z h.2).le),
          poGam_hom xstar (fun x => (N n x : ℝ)) (θ n) n hn0' y,
          poGam_hom xstar (fun x => (N n x : ℝ)) (θ n) n hn0' z,
          mul_div_mul_left _ _ hn0'.ne']
      · show Tendsto (fun n => (if y ≠ xstar ∧ z ≠ xstar then
          poGam xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            poGam xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)) atTop (𝓝 1)
        simp only [if_neg h]
        exact tendsto_const_nhds
  · intro j q hq
    cases j with
    | none => exact poC0_contAt xstar q μ hq hμpos hxstar
    | some yz =>
      obtain ⟨y, z⟩ := yz
      by_cases h : y ≠ xstar ∧ z ≠ xstar
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          poGam xstar pθ.1 pθ.2 y / poGam xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_pos h]
        exact (poGam_contAt xstar y q μ hq hμpos).div
          (poGam_contAt xstar z q μ hq hμpos)
          (poGam_pos xstar z q μ (hq _) (hq _) (hμpos _) (hμpos _) (hxstar z h.2)).ne'
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          poGam xstar pθ.1 pθ.2 y / poGam xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_neg h]
        exact continuousAt_const


/-- closed-form balance conditions at the true means imply optimality (Poisson) -/
lemma po_opt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → lam x < lam xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) (hC : ∀ j, poC xstar j q lam = 1)
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (lam y) (lam xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (lam y)) ≤
      (⨅ v ∈ Icc (lam x) (lam xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q x) * rateE Fam x v (lam x)) := by
  have hbt : ∀ w, w ≠ xstar → lam w < poU xstar q lam w ∧ poU xstar q lam w < lam xstar :=
    fun w hw => poU_between xstar w q lam (hq _) (hq _) (hlam _) (hlam _) (hxstar w hw)
  have hmin : ∀ w, w ≠ xstar → ∀ v ∈ Icc (lam w) (lam xstar),
      ENNReal.ofReal (q xstar) * rateE Fam xstar (poU xstar q lam w) (lam xstar) +
        ENNReal.ofReal (q w) * rateE Fam w (poU xstar q lam w) (lam w) ≤
      ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (lam w) := by
    intro w hw v hv
    obtain ⟨b1, b2⟩ := hbt w hw
    have hv0 : 0 < v := lt_of_lt_of_le (hlam w) hv.1
    rw [pq_val Fam hFam lam hlam xstar w q hq _ ((hlam w).trans b1),
      pq_val Fam hFam lam hlam xstar w q hq v hv0]
    exact ENNReal.ofReal_le_ofReal
      (pq_min _ _ _ _ v _ (hq xstar) (hq w) (hlam xstar) (hlam w) hv0 rfl)
  have hpos : ∀ w, w ≠ xstar → 0 < rateE Fam w (poU xstar q lam w) (lam w) := by
    intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < poU xstar q lam w := (hlam w).trans b1
    rw [pq_rate Fam hFam w _ _ (hlam _) hU0, ENNReal.ofReal_pos]
    exact pq_psi_pos _ _ hU0 (hlam w) b1.ne'
  have hfin : ∀ w, w ≠ xstar → rateE Fam w (poU xstar q lam w) (lam w) ≠ ⊤ ∧
      rateE Fam xstar (poU xstar q lam w) (lam xstar) ≠ ⊤ := by
    intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < poU xstar q lam w := (hlam w).trans b1
    rw [pq_rate Fam hFam w _ _ (hlam _) hU0, pq_rate Fam hFam xstar _ _ (hlam _) hU0]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have h5 : poC0 xstar q lam = 1 := hC none
  have h5' : ∑ w ∈ Finset.univ.erase xstar, rateE Fam xstar (poU xstar q lam w) (lam xstar) /
      rateE Fam w (poU xstar q lam w) (lam w) = 1 := by
    have hterm : ∀ w ∈ Finset.univ.erase xstar,
        rateE Fam xstar (poU xstar q lam w) (lam xstar) / rateE Fam w (poU xstar q lam w) (lam w) =
        ENNReal.ofReal (poPsi (poU xstar q lam w) (lam xstar) / poPsi (poU xstar q lam w) (lam w)) := by
      intro w hw
      have hw' := Finset.ne_of_mem_erase hw
      obtain ⟨b1, _⟩ := hbt w hw'
      have hU0 : 0 < poU xstar q lam w := (hlam w).trans b1
      rw [pq_rate Fam hFam xstar _ _ (hlam _) hU0, pq_rate Fam hFam w _ _ (hlam _) hU0]
      simp only [poPsi]
      rw [ENNReal.ofReal_div_of_pos (pq_psi_pos _ _ hU0 (hlam w) b1.ne')]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
    · unfold poC0 at h5; rw [h5, ENNReal.ofReal_one]
    intro w hw
    have hw' := Finset.ne_of_mem_erase hw
    obtain ⟨b1, _⟩ := hbt w hw'
    have hU0 : 0 < poU xstar q lam w := (hlam w).trans b1
    exact div_nonneg (pq_psi_nonneg _ _ hU0 (hlam xstar)) (pq_psi_nonneg _ _ hU0 (hlam w))
  have hG : ∀ y z, y ≠ xstar → z ≠ xstar → poGam xstar q lam y = poGam xstar q lam z := by
    intro y z hy hz
    have := hC (some (y, z))
    simp only [poC, if_pos (And.intro hy hz)] at this
    exact (div_eq_one_iff_eq
      (poGam_pos xstar z q lam (hq _) (hq _) (hlam _) (hlam _) (hxstar z hz)).ne').1 this
  have h6' : ∀ y z, y ≠ xstar → z ≠ xstar →
      (⨅ v ∈ Icc (lam y) (lam xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q y) * rateE Fam y v (lam y)) =
      (⨅ v ∈ Icc (lam z) (lam xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (q z) * rateE Fam z v (lam z)) := by
    intro y z hy hz
    rw [pq_inf Fam hFam lam hlam xstar y (hxstar y hy) q hq (poU xstar q lam y) rfl,
      pq_inf Fam hFam lam hlam xstar z (hxstar z hz) q hq (poU xstar q lam z) rfl]
    have := hG y z hy hz
    unfold poGam poPsi at this
    rw [this]
  exact balance_conditions_optimal Fam lam xstar q (fun z => (hq z).le) hq1
    (poU xstar q lam) (fun w hw => ⟨(hbt w hw).1.le, (hbt w hw).2.le⟩) hmin hpos hfin h5' h6'
    β hβ hβ1 x hx

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
        ∀ x : Fin M,
          Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  have hne : ∃ x, x ≠ xstar := by
    by_contra h
    push_neg at h
    have : (⟨0, by omega⟩ : Fin M) = ⟨1, by omega⟩ := (h _).trans (h _).symm
    simp at this
  have huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, poC xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, poC xstar j β μ = 1) → α = β := by
    intro α β hα hβ
    exact poisson_optimal_allocation_unique Fam hFam μ hμpos xstar hxstar α β hα.1 hα.2.1
      hβ.1 hβ.2.1 hne
      (fun δ hδ hδ1 x hx => po_opt Fam hFam μ hμpos xstar hxstar α hα.1 hα.2.1 hα.2.2 δ
        (fun z => (hδ z).le) hδ1 x hx)
      (fun δ hδ hδ1 x hx => po_opt Fam hFam μ hμpos xstar hxstar β hβ.1 hβ.2.1 hβ.2.2 δ
        (fun z => (hδ z).le) hδ1 x hx)
  have hmain := bold_learns_optimality_conditions_poisson_ae hM P Fam hFam μ hμ hμpos xstar hxstar
    W hW θ0 X hX
  have hord := bold_same_order_poisson_ae hM P Fam hFam μ hμ hμpos W hW θ0 X hX
  have hlaw : ∀ x, Integrable id (Fam x (μ x)) ∧ ∫ t, t ∂(Fam x (μ x)) = μ x := by
    intro x
    rw [hFam, if_pos (hμpos x)]
    have := pa_mean (μ x).toNNReal
    rwa [Real.coe_toNNReal _ (hμpos x).le] at this
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]; exact (hlaw x).1
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0]
      exact (hlaw x).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  filter_upwards [hmain, hord, hslln] with ω h1 h2 h4 h3
  have h1 := h1 h3
  have h2 := h2 h3
  set N := fun n => sampleCount (fun m => X m ω) n with hN
  have hsum : ∀ n, ∑ x, N n x = n := fun n => sampleCount_sum _ n
  have hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x := by
    rw [eventually_all]; intro x; exact (h3 x).eventually_ge_atTop 1
  obtain ⟨c, hc, hlow⟩ := alloc_lower N hsum hpos h2
  obtain ⟨α, hα, hαt⟩ := po_path Fam hFam μ hμpos xstar hxstar N
    (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) hsum c hc hlow
    (fun x => sampleMean_tendsto θ0 _ _ x (μ x) (h4 x) (h3 x)) h1.1 h1.2 huniq
  exact ⟨α, hα.1, hα.2.1, po_opt Fam hFam μ hμpos xstar hxstar α hα.1 hα.2.1 hα.2.2,
    fun x => tendsto_pi_nhds.1 hαt x⟩
