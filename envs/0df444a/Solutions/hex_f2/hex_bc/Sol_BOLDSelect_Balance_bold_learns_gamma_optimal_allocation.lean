-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_gamma_optimal_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:23:12.11466+00:00
-- url     : https://prove2.me/submissions/d6b8133f-620c-4a6f-9b23-49224876be6e

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_e6.hex_89.Thm_BOLDSelect_Balance_gammaRate_gamma
import Theorems.hex_21.hex_80.Thm_BOLDSelect_Balance_balanceSum_gamma
import Theorems.hex_bf.hex_df.Thm_BOLDSelect_Balance_proportions_converge_of_limit_conditions
import Theorems.hex_9e.hex_4d.Thm_BOLDSelect_Balance_gamma_closed_form_balance_optimal
import Theorems.hex_04.hex_d3.Thm_BOLDSelect_Balance_gamma_optimal_allocation_unique
import Theorems.hex_b8.hex_96.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_gamma
import Theorems.hex_b5.hex_dd.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_gamma
import Theorems.hex_95.hex_3a.Thm_BOLDSelect_Balance_bold_consistency_gamma
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

noncomputable def gaU {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  (p xstar * k xstar + p x * k x) / (p xstar * k xstar / θ xstar + p x * k x / θ x)

noncomputable def gaPhi (s : ℝ) : ℝ := s - 1 - Real.log s

noncomputable def gaC0 {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (p θ : Fin M → ℝ) : ℝ :=
  ∑ x ∈ univ.erase xstar, k xstar * gaPhi (gaU k xstar p θ x / θ xstar) /
    (k x * gaPhi (gaU k xstar p θ x / θ x))

noncomputable def gaGam {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  p xstar * k xstar * Real.log (θ xstar / gaU k xstar p θ x) +
    p x * k x * Real.log (θ x / gaU k xstar p θ x)

lemma gaPhi_pos (s : ℝ) (hs : 0 < s) (h1 : s ≠ 1) : 0 < gaPhi s := by
  have := Real.log_lt_sub_one_of_pos hs h1; unfold gaPhi; linarith

lemma gaPhi_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ gaPhi s := by
  have := Real.log_le_sub_one_of_pos hs; unfold gaPhi; linarith

lemma gaU_between {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar) (hθ2 : 0 < θ x) (hlt : θ x < θ xstar) :
    θ x < gaU k xstar p θ x ∧ gaU k xstar p θ x < θ xstar := by
  have hA : 0 < p xstar * k xstar := mul_pos hp1 (hk _)
  have hB : 0 < p x * k x := mul_pos hp2 (hk _)
  have hL0 : 0 < p xstar * k xstar / θ xstar + p x * k x / θ x := by positivity
  unfold gaU
  constructor
  · rw [lt_div_iff₀ hL0]
    have : θ x * (p xstar * k xstar / θ xstar) < p xstar * k xstar := by
      rw [mul_div_assoc', div_lt_iff₀ hθ1]; nlinarith
    have h2 : θ x * (p x * k x / θ x) = p x * k x := by field_simp
    nlinarith
  · rw [div_lt_iff₀ hL0, mul_add]
    have h1 : θ xstar * (p xstar * k xstar / θ xstar) = p xstar * k xstar := by field_simp
    have h2 : p x * k x < θ xstar * (p x * k x / θ x) := by
      rw [mul_div_assoc', lt_div_iff₀ hθ2]; nlinarith
    linarith

/-- the closed-form pairwise rate equals the objective at the minimiser, hence is positive -/
lemma gaGam_pos {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar) (hθ2 : 0 < θ x) (hlt : θ x < θ xstar) :
    0 < gaGam k xstar p θ x := by
  obtain ⟨b1, b2⟩ := gaU_between k hk xstar x p θ hp1 hp2 hθ1 hθ2 hlt
  set U := gaU k xstar p θ x with hU
  have hU0 : 0 < U := hθ2.trans b1
  have hD : 0 < p xstar * k xstar / θ xstar + p x * k x / θ x := by
    have := hk xstar; have := hk x; positivity
  have hUD : U * (p xstar * k xstar / θ xstar + p x * k x / θ x) = p xstar * k xstar + p x * k x := by
    rw [hU]; unfold gaU; rw [div_mul_cancel₀ _ hD.ne']
  have e : gaGam k xstar p θ x =
      p xstar * k xstar * gaPhi (U / θ xstar) + p x * k x * gaPhi (U / θ x) := by
    unfold gaGam gaPhi
    rw [← hU]
    have l1 : Real.log (θ xstar / U) = - Real.log (U / θ xstar) := by rw [← Real.log_inv, inv_div]
    have l2 : Real.log (θ x / U) = - Real.log (U / θ x) := by rw [← Real.log_inv, inv_div]
    rw [l1, l2]
    have e1 : p xstar * k xstar * (U / θ xstar) + p x * k x * (U / θ x) =
        p xstar * k xstar + p x * k x := by rw [← hUD]; ring
    linear_combination -e1
  rw [e]
  have h1 := gaPhi_nonneg _ (div_pos hU0 hθ1)
  have h2 := gaPhi_pos _ (div_pos hU0 hθ2) (by rw [Ne, div_eq_one_iff_eq hθ2.ne']; exact b1.ne')
  have := mul_pos hp2 (hk x)
  have := mul_pos hp1 (hk xstar)
  nlinarith [mul_pos this h2]

lemma gaU_hom {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : gaU k xstar (fun y => N y / n) θ x = gaU k xstar N θ x := by
  unfold gaU
  have e1 : N xstar / n * k xstar + N x / n * k x = (N xstar * k xstar + N x * k x) / n := by ring
  have e2 : N xstar / n * k xstar / θ xstar + N x / n * k x / θ x =
      (N xstar * k xstar / θ xstar + N x * k x / θ x) / n := by ring
  rw [e1, e2, div_div_div_cancel_right₀ hn.ne']

lemma gaGam_hom {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : gaGam k xstar N θ x = n * gaGam k xstar (fun y => N y / n) θ x := by
  unfold gaGam
  rw [gaU_hom k xstar N θ n hn x]
  field_simp

lemma gaC0_hom {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n) :
    gaC0 k xstar (fun y => N y / n) θ = gaC0 k xstar N θ := by
  unfold gaC0
  refine sum_congr rfl fun x _ => ?_
  rw [gaU_hom k xstar N θ n hn x]

/-- continuity of the minimiser in (proportions, parameters) -/
lemma gaU_contAt {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => gaU k xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold gaU
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  have c2 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) := fun y =>
    (continuous_apply y).comp continuous_snd
  have hD : q xstar * k xstar / μ xstar + q x * k x / μ x ≠ 0 := by
    have := hq xstar; have := hq x; have := hk xstar; have := hk x
    have := hμ xstar; have := hμ x; positivity
  apply ContinuousAt.div
  · exact (((c1 xstar).mul continuous_const).add ((c1 x).mul continuous_const)).continuousAt
  · apply ContinuousAt.add
    · exact ((c1 xstar).continuousAt.mul continuousAt_const).div (c2 xstar).continuousAt (hμ xstar).ne'
    · exact ((c1 x).continuousAt.mul continuousAt_const).div (c2 x).continuousAt (hμ x).ne'
  · exact hD

lemma gaC0_contAt {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) (hlt : ∀ x, x ≠ xstar → μ x < μ xstar) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => gaC0 k xstar pθ.1 pθ.2) (q, μ) := by
  unfold gaC0
  have c2 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) := fun y =>
    (continuous_apply y).comp continuous_snd
  refine tendsto_finsetSum _ fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, b2⟩ := gaU_between k hk xstar x q μ (hq _) (hq _) (hμ _) (hμ _) (hlt x hx')
  have hU0 : 0 < gaU k xstar q μ x := (hμ x).trans b1
  have hUc := gaU_contAt k hk xstar x q μ hq hμ
  have hphi : ∀ y, ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      gaPhi (gaU k xstar pθ.1 pθ.2 x / pθ.2 y)) (q, μ) := by
    intro y
    unfold gaPhi
    have hr : ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => gaU k xstar pθ.1 pθ.2 x / pθ.2 y)
        (q, μ) := hUc.div (c2 y).continuousAt (hμ y).ne'
    exact (hr.sub continuousAt_const).sub (hr.log (div_pos hU0 (hμ y)).ne')
  have hden : k x * gaPhi (gaU k xstar q μ x / μ x) ≠ 0 := by
    have := gaPhi_pos _ (div_pos hU0 (hμ x)) (by rw [Ne, div_eq_one_iff_eq (hμ x).ne']; exact b1.ne')
    have := hk x; positivity
  exact ((continuousAt_const.mul (hphi xstar)).div (continuousAt_const.mul (hphi x)) hden).tendsto

lemma gaGam_contAt {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x) (hlt : μ x < μ xstar) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => gaGam k xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold gaGam
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  have c2 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) := fun y =>
    (continuous_apply y).comp continuous_snd
  obtain ⟨b1, b2⟩ := gaU_between k hk xstar x q μ (hq _) (hq _) (hμ _) (hμ _) hlt
  have hU0 : 0 < gaU k xstar q μ x := (hμ x).trans b1
  have hUc := gaU_contAt k hk xstar x q μ hq hμ
  have hl : ∀ y, ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      Real.log (pθ.2 y / gaU k xstar pθ.1 pθ.2 x)) (q, μ) := fun y =>
    ((c2 y).continuousAt.div hUc hU0.ne').log (div_pos (hμ y) hU0).ne'
  exact ((((c1 xstar).continuousAt.mul continuousAt_const).mul (hl xstar)).add
    (((c1 x).continuousAt.mul continuousAt_const).mul (hl x)))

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

lemma ga_balanceSum_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (xstar : Fin M) (hN : ∀ x, 0 < N x)
    (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    balanceSum Fam N θ xstar = ENNReal.ofReal (gaC0 k xstar (fun x => (N x : ℝ)) θ) := by
  have hNr : ∀ x, 0 < (N x : ℝ) := fun x => by exact_mod_cast hN x
  rw [balanceSum_gamma Fam k hk hFam N θ hθ xstar (fun x _ => by have := hN x; omega)
    (fun x => gaU k xstar (fun y => (N y : ℝ)) θ x) (fun x => rfl)]
  unfold gaC0
  have hterm : ∀ x ∈ univ.erase xstar,
      ENNReal.ofReal (k xstar * (gaU k xstar (fun y => (N y : ℝ)) θ x / θ xstar - 1 -
        Real.log (gaU k xstar (fun y => (N y : ℝ)) θ x / θ xstar))) /
      ENNReal.ofReal (k x * (gaU k xstar (fun y => (N y : ℝ)) θ x / θ x - 1 -
        Real.log (gaU k xstar (fun y => (N y : ℝ)) θ x / θ x))) =
      ENNReal.ofReal (k xstar * gaPhi (gaU k xstar (fun y => (N y : ℝ)) θ x / θ xstar) /
        (k x * gaPhi (gaU k xstar (fun y => (N y : ℝ)) θ x / θ x))) := by
    intro x hx
    have hx' := ne_of_mem_erase hx
    obtain ⟨b1, _⟩ := gaU_between k hk xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _) (hθ _)
      (hlt x hx')
    have hU0 := (hθ x).trans b1
    have hQ : 0 < k x * gaPhi (gaU k xstar (fun y => (N y : ℝ)) θ x / θ x) :=
      mul_pos (hk x) (gaPhi_pos _ (div_pos hU0 (hθ x))
        (by rw [Ne, div_eq_one_iff_eq (hθ x).ne']; exact b1.ne'))
    rw [ENNReal.ofReal_div_of_pos hQ]
    rfl
  rw [sum_congr rfl hterm, ENNReal.ofReal_sum_of_nonneg]
  intro x hx
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, _⟩ := gaU_between k hk xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _) (hθ _)
    (hlt x hx')
  have hU0 := (hθ x).trans b1
  have := gaPhi_nonneg _ (div_pos hU0 (hθ xstar))
  have := gaPhi_nonneg _ (div_pos hU0 (hθ x))
  have := hk xstar; have := hk x
  positivity

lemma ga_gammaRate_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (xstar y : Fin M) (hN : ∀ x, 0 < N x) :
    gammaRate Fam N θ xstar y = ENNReal.ofReal (gaGam k xstar (fun x => (N x : ℝ)) θ y) := by
  rw [gammaRate_gamma Fam k hk hFam N θ xstar y (hθ _) (hθ _) (by have := hN xstar; omega)
    (gaU k xstar (fun x => (N x : ℝ)) θ y) rfl]
  rfl

/-- the conditions used along a path -/
noncomputable def gaC {M : ℕ} (k : Fin M → ℝ) (xstar : Fin M) :
    Option (Fin M × Fin M) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ
  | none => fun p θ => gaC0 k xstar p θ
  | some yz => fun p θ => if yz.1 ≠ xstar ∧ yz.2 ≠ xstar then
      gaGam k xstar p θ yz.1 / gaGam k xstar p θ yz.2 else 1

lemma gaC0_nonneg {M : ℕ} (k : Fin M → ℝ) (hk : ∀ x, 0 < k x) (xstar : Fin M) (p θ : Fin M → ℝ)
    (hp : ∀ x, 0 < p x) (hθ : ∀ x, 0 < θ x) (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    0 ≤ gaC0 k xstar p θ := by
  unfold gaC0
  refine sum_nonneg fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨b1, _⟩ := gaU_between k hk xstar x p θ (hp _) (hp _) (hθ _) (hθ _) (hlt x hx')
  have hU0 := (hθ x).trans b1
  have := gaPhi_nonneg _ (div_pos hU0 (hθ xstar))
  have := gaPhi_nonneg _ (div_pos hU0 (hθ x))
  have := hk xstar; have := hk x
  positivity

/-- along a path: BOLD's limits force the proportions to converge -/
lemma ga_path {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (hsum : ∀ n, ∑ x, N n x = n)
    (c : Fin M → ℝ) (hc : ∀ x, 0 < c x) (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (h1 : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (h2 : ∀ y z : Fin M, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1))
    (huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, gaC k xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, gaC k xstar j β μ = 1) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, gaC k xstar j α μ = 1) ∧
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
  refine proportions_converge_of_limit_conditions N θ μ hsum c hc hlow hθ (gaC k xstar) ?_ ?_ huniq
  · intro j
    cases j with
    | none =>
      have ht : Tendsto (fun n => (balanceSum Fam (N n) (θ n) xstar).toReal) atTop (𝓝 1) := by
        have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
        rw [ENNReal.toReal_one] at this; exact this
      refine ht.congr' (hev.mono fun n hn => ?_)
      obtain ⟨hn0, hN, hθn, hlt⟩ := hn
      have hNr : ∀ x, 0 < (N n x : ℝ) := fun x => by exact_mod_cast hN x
      show (balanceSum Fam (N n) (θ n) xstar).toReal = gaC0 k xstar (fun x => (N n x : ℝ) / n) (θ n)
      rw [ga_balanceSum_eq Fam k hk hFam (N n) (θ n) hθn xstar hN hlt,
        ENNReal.toReal_ofReal (gaC0_nonneg k hk xstar _ _ hNr hθn hlt),
        gaC0_hom k xstar (fun x => (N n x : ℝ)) (θ n) n (by exact_mod_cast hn0)]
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
        have hpos : ∀ w, w ≠ xstar → 0 < gaGam k xstar (fun x => (N n x : ℝ)) (θ n) w :=
          fun w hw => gaGam_pos k hk xstar w _ _ (hNr _) (hNr _) (hθn _) (hθn _) (hlt w hw)
        show _ = (if y ≠ xstar ∧ z ≠ xstar then
          gaGam k xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            gaGam k xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)
        rw [if_pos h, ga_gammaRate_eq Fam k hk hFam (N n) (θ n) hθn xstar y hN,
          ga_gammaRate_eq Fam k hk hFam (N n) (θ n) hθn xstar z hN,
          ← ENNReal.ofReal_div_of_pos (hpos z h.2),
          ENNReal.toReal_ofReal (div_nonneg (hpos y h.1).le (hpos z h.2).le),
          gaGam_hom k xstar (fun x => (N n x : ℝ)) (θ n) n hn0' y,
          gaGam_hom k xstar (fun x => (N n x : ℝ)) (θ n) n hn0' z,
          mul_div_mul_left _ _ hn0'.ne']
      · show Tendsto (fun n => (if y ≠ xstar ∧ z ≠ xstar then
          gaGam k xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            gaGam k xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)) atTop (𝓝 1)
        simp only [if_neg h]
        exact tendsto_const_nhds
  · intro j q hq
    cases j with
    | none => exact gaC0_contAt k hk xstar q μ hq hμpos hxstar
    | some yz =>
      obtain ⟨y, z⟩ := yz
      by_cases h : y ≠ xstar ∧ z ≠ xstar
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          gaGam k xstar pθ.1 pθ.2 y / gaGam k xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_pos h]
        exact (gaGam_contAt k hk xstar y q μ hq hμpos (hxstar y h.1)).div
          (gaGam_contAt k hk xstar z q μ hq hμpos (hxstar z h.2))
          (gaGam_pos k hk xstar z q μ (hq _) (hq _) (hμpos _) (hμpos _) (hxstar z h.2)).ne'
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          gaGam k xstar pθ.1 pθ.2 y / gaGam k xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_neg h]
        exact continuousAt_const

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  have hne : ∃ x, x ≠ xstar := by
    by_contra h
    push Not at h
    have : (⟨0, by omega⟩ : Fin M) = ⟨1, by omega⟩ := (h _).trans (h _).symm
    simp at this
  -- the limit conditions imply optimality
  have hoptOf : ∀ α : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ j, gaC k xstar j α μ = 1) →
      ∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by
    intro α hα hα1 hC β hβ hβ1 x hx
    have h5 := hC none
    have h6 : ∀ y z, y ≠ xstar → z ≠ xstar → gaGam k xstar α μ y = gaGam k xstar α μ z := by
      intro y z hy hz
      have := hC (some (y, z))
      simp only [gaC, if_pos (And.intro hy hz)] at this
      exact (div_eq_one_iff_eq
        (gaGam_pos k hk xstar z α μ (hα _) (hα _) (hμpos _) (hμpos _) (hxstar z hz)).ne').1 this
    exact gamma_closed_form_balance_optimal Fam k hk hFam μ hμpos xstar hxstar α hα hα1
      (gaU k xstar α μ) (fun x => rfl) h5 h6 β hβ hβ1 x hx
  have huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, gaC k xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, gaC k xstar j β μ = 1) → α = β := by
    intro α β hα hβ
    exact gamma_optimal_allocation_unique Fam k hk hFam μ hμpos xstar hxstar α β hα.1 hα.2.1
      hβ.1 hβ.2.1 hne
      (fun δ hδ hδ1 x hx => hoptOf α hα.1 hα.2.1 hα.2.2 δ (fun z => (hδ z).le) hδ1 x hx)
      (fun δ hδ hδ1 x hx => hoptOf β hβ.1 hβ.2.1 hβ.2.2 δ (fun z => (hδ z).le) hδ1 x hx)
  have hmain := bold_learns_optimality_conditions_gamma hM P Fam k hk hFam μ hμ hμpos xstar hxstar
    W hW θ0 hθ0 X hX
  have hord := bold_sample_sizes_same_order_gamma hM P Fam k hk hFam μ hμ hμpos W hW θ0 hθ0 X hX
  have hcons := bold_consistency_gamma hM P Fam k hk hFam μ hμ hμpos W hW θ0 hθ0 X hX
  obtain ⟨-, hΘ, -⟩ := assumptions_gamma Fam k hk hFam μ (fun x => μ x / 2) (fun x => μ x + 1)
    (fun x => by have := hμpos x; linarith)
    (fun x => by have := hμpos x; exact ⟨by linarith, by linarith, by linarith⟩)
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]
        exact (hΘ.2.1 x (μ x) (hμpos x)).1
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
      exact (hΘ.2.1 x (μ x) (hμpos x)).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hpath : ∀ᵐ ω ∂P, ∃ α : Fin M → ℝ,
      ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, gaC k xstar j α μ = 1) ∧
      Tendsto (fun n => fun x => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 α) := by
    filter_upwards [hmain, hord, hcons, hslln] with ω h1 h2 h3 h4
    set N := fun n => sampleCount (fun m => X m ω) n with hN
    have hsum : ∀ n, ∑ x, N n x = n := fun n => sampleCount_sum _ n
    have hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x := by
      rw [eventually_all]; intro x; exact (h3 x).eventually_ge_atTop 1
    obtain ⟨c, hc, hlow⟩ := alloc_lower N hsum hpos h2
    exact ga_path Fam k hk hFam μ hμpos xstar hxstar N
      (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) hsum c hc hlow
      (fun x => sampleMean_tendsto θ0 _ _ x (μ x) (h4 x) (h3 x)) h1.1 h1.2 huniq
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω0, α, hα, -⟩ := hpath.exists
  refine ⟨α, hα.1, hα.2.1, hoptOf α hα.1 hα.2.1 hα.2.2, ?_⟩
  filter_upwards [hpath] with ω ⟨β, hβ, hβt⟩
  have := huniq β α hβ hα
  subst this
  exact fun x => tendsto_pi_nhds.1 hβt x


