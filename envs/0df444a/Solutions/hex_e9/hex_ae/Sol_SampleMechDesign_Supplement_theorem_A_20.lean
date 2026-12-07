-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_20
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:33:17.505569+00:00
-- url     : https://prove2.me/submissions/95710dde-4a20-4a68-bacf-99b199e383b7

import Mathlib
import Definitions.hex_17.hex_c0.Def_SampleMechDesign_Supplement_amaProfit

open MeasureTheory

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.20, quantifier order corrected.** Balcan, Sandholm, Vitercik,
arXiv:1705.00243v6, p.36. For any `n`, `m` and any `ε ∈ (0, 1)` there is a (finitely supported)
distribution `D` over additive valuation vectors such that, for every sample size `N` with
`1 ≤ N ≤ (n^m − n)/2`, with probability `1` over `S ∼ D^N` there is a λ-auction `M*` with

`(1/|S|) ∑_{v ∈ S} profit_{M*}(v) − E_{v∼D}[profit_{M*}(v)] > ε`.

**Formalization Note.**
* Correction: the paper fixes `M*` before the sample, and that is false: for `N = 1`,
  `profit_{M*}(v) − E_D[profit_{M*}] > ε` cannot hold for `D`-almost every `v` (it fails for the
  `v` of least profit in the support of `D`, or on a set of positive measure). The proof chooses
  `M*` after `S` (the `M_H` of Theorem A.17 with `H` the sampled points), and that is the order
  stated here.
* `N ≥ 1` excludes the empty sample, for which the paper's average `(1/|S|) ∑` is undefined.
  For `n ≤ 1` or `m ≤ 1` there is no admissible `N` (`n^m − n ≤ 0`), so the statement is
  trivially true there; no restriction on `n`, `m` is imposed. Zero cost, as in the construction.
* `D` is finitely supported, so every expectation is a finite weighted sum (no integrability
  junk). The statement holds for every tie-breaking rule `tb`. -/
theorem solution {n m : ℕ}
    (tb : BVal n m → Finset (Alloc n m) → Alloc n m) (htb : IsChoice tb) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ D : ProbabilityMeasure (AVal n m), (∃ s : Finset (AVal n m), (D : Measure (AVal n m)) (↑s)ᶜ = 0) ∧
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ ((n : ℝ) ^ m - n) / 2 →
        ∀ᵐ S ∂(Measure.pi fun _ : Fin N => (D : Measure (AVal n m))),
          ∃ lam : Alloc n m → ℝ, (∀ Q, 0 ≤ lam Q) ∧
            ε < (1 / (N : ℝ)) * ∑ i, amaProfit (fun _ => 0) tb (fun _ => 1) lam (additiveVal (S i)) -
              ∫ v, amaProfit (fun _ => 0) tb (fun _ => 1) lam (additiveVal v) ∂(D : Measure (AVal n m)) := by
                have keyGen : ∀ (i0 : Fin m) (A R : ℝ), 0 < R → R < A → ∀ b k : Fin n,
                    amaProfit (fun _ => 0) tb (fun _ => 1) (fun Q : Alloc n m => if Q i0 = some k then 0 else R)
                      (additiveVal (fun j i => if j = b ∧ i = i0 then A else 0)) = if b = k then R else 0 := by
                  intro i0 A R hR hRA
                  intro b k
                  set lam : Alloc n m → ℝ := fun Q : Alloc n m => if Q i0 = some k then 0 else R with hlam
                  set v : BVal n m := additiveVal (fun j i => if j = b ∧ i = i0 then A else 0) with hv
                  have h1 : ∀ j (Q : Alloc n m), v j (Q.bundle j) = if j = b ∧ Q i0 = some b then A else 0 := by
                    intro j Q
                    simp only [hv, additiveVal, Alloc.bundle]
                    by_cases hj : j = b
                    · subst hj
                      simp [Finset.sum_ite_eq']
                    · simp [hj]
                  have hlam0 : ∀ Q, 0 ≤ lam Q := by
                    intro Q; simp only [hlam]; split_ifs <;> linarith
                  have hlamR : ∀ Q, lam Q ≤ R := by
                    intro Q; simp only [hlam]; split_ifs <;> linarith
                  have hscore : ∀ Q, amaScore (fun _ => 0) (fun _ => 1) lam v Q
                      = (if Q i0 = some b then A else 0) + lam Q := by
                    intro Q
                    simp only [amaScore, h1, one_mul, sub_zero]
                    congr 1
                    simp [ite_and, Finset.sum_ite_eq']
                  have hscoreW : ∀ j Q, amaScoreWithout (fun _ => 0) j (fun _ => 1) lam v Q
                      = (if j ≠ b ∧ Q i0 = some b then A else 0) + lam Q := by
                    intro j Q
                    simp only [amaScoreWithout, h1, one_mul, sub_zero]
                    congr 1
                    simp [ite_and, Finset.sum_ite_eq', eq_comm]
                  set Qs := amaAllocation (fun _ => 0) tb (fun _ => 1) lam v with hQs
                  have hne : (amaArgmax (fun _ => 0) (fun _ => 1) lam v).Nonempty := by
                    obtain ⟨Q, -, hQ⟩ := Finset.exists_max_image Finset.univ
                      (amaScore (fun _ => 0) (fun _ => 1) lam v) Finset.univ_nonempty
                    exact ⟨Q, by simp [amaArgmax]; exact fun Q' => hQ Q' (Finset.mem_univ _)⟩
                  have hQsmem := htb v _ hne
                  have hQs0 : Qs i0 = some b := by
                    have hmax : amaScore (fun _ => 0) (fun _ => 1) lam v (fun _ => some b) ≤
                        amaScore (fun _ => 0) (fun _ => 1) lam v Qs := (Finset.mem_filter.1 hQsmem).2 _
                    rw [hscore, hscore] at hmax
                    by_contra hc
                    simp only [hc, if_false, if_true] at hmax
                    have := hlamR Qs
                    have := hlam0 (fun _ => some b)
                    linarith
                  have hpay : ∀ j, amaPayment (fun _ => 0) tb j (fun _ => 1) lam v =
                      if j = b then (if b = k then R else 0) else 0 := by
                    intro j
                    simp only [amaPayment, ← hQs, div_one]
                    rw [one_mul]
                    have hW : amaWelfareWithout (fun _ => 0) j (fun _ => 1) lam v =
                        if j = b then R else A + (if b = k then 0 else R) := by
                      apply le_antisymm
                      · apply Finset.sup'_le
                        intro Q hQ
                        rw [hscoreW]
                        by_cases hj : j = b
                        · subst hj
                          have := hlamR Q
                          simpa using this
                        · by_cases hQ0 : Q i0 = some b
                          · simp [hj, hQ0, hlam]
                          · simp only [hj, hQ0, ne_eq, not_false_eq_true, and_false, if_false, if_true, zero_add]
                            have := hlamR Q
                            split_ifs <;> linarith
                      · by_cases hj : j = b
                        · subst hj
                          refine Finset.le_sup'_of_le _ (b := fun _ => none) ?_ ?_
                          · simp [Alloc.bundle]
                          · rw [hscoreW]; simp [hlam]
                        · refine Finset.le_sup'_of_le _ (b := fun _ => some b) ?_ ?_
                          · simp [Alloc.bundle, Finset.filter_eq_empty_iff, Ne.symm hj]
                          · rw [hscoreW]; simp [hlam, hj]
                    rw [hW, hscoreW]
                    simp only [hQs0, hlam]
                    by_cases hj : j = b
                    · subst hj; by_cases hjk : j = k <;> simp [hjk]
                    · simp [hj]
                  simp only [amaProfit, hpay, sub_zero, ← hQs]
                  simp [Finset.sum_ite_eq']
                by_cases hnm : 2 ≤ n ∧ 1 ≤ m
                swap
                · refine ⟨⟨Measure.dirac 0, inferInstance⟩, ⟨{0}, ?_⟩, ?_⟩
                  · show Measure.dirac (0 : AVal n m) _ = 0
                    simp [Measure.dirac_apply]
                  · intro N hN1 hN2
                    exfalso
                    have h1 : (n:ℝ)^m - n ≤ 1 := by
                      rcases Nat.lt_or_ge n 2 with h | h
                      · interval_cases n
                        · rcases m with _ | m <;> simp
                        · simp
                      · have : m = 0 := by omega
                        subst this; simp
                    have : (1:ℝ) ≤ N := by exact_mod_cast hN1
                    linarith
                obtain ⟨hn, hm⟩ := hnm
                set i0 : Fin m := ⟨0, by omega⟩ with hi0
                set b0 : Fin n := ⟨0, by omega⟩ with hb0
                set b1 : Fin n := ⟨1, by omega⟩ with hb1
                have hb : b0 ≠ b1 := by simp [hb0, hb1, Fin.ext_iff]
                set M : ℝ := (n:ℝ)^m with hM
                have hM1 : 1 ≤ M := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
                set R : ℝ := 2 * M with hRdef
                set A : ℝ := 2 * M + 1 with hAdef
                set p : ℝ := 1 / (2 * M) with hpdef
                have hp0 : 0 ≤ p := by positivity
                have hp1 : p ≤ 1 := by rw [hpdef, div_le_one (by linarith)]; linarith
                have hpR : p * R = 1 := by rw [hpdef, hRdef]; field_simp
                have hR : 0 < R := by linarith
                have hRA : R < A := by linarith
                set xv : Fin n → AVal n m := fun b j i => if j = b ∧ i = i0 then A else 0 with hxv
                set lamK : Fin n → Alloc n m → ℝ := fun k Q => if Q i0 = some k then 0 else R with hlamK
                have hlamK0 : ∀ k Q, 0 ≤ lamK k Q := by
                  intro k Q; simp only [hlamK]; split_ifs <;> linarith
                have key : ∀ b k : Fin n, amaProfit (fun _ => 0) tb (fun _ => 1) (lamK k)
                    (additiveVal (xv b)) = if b = k then R else 0 := by
                  exact keyGen i0 A R hR hRA
                have hx : xv b0 ≠ xv b1 := by
                  intro h
                  have := congrFun (congrFun h b0) i0
                  simp [hxv, hb] at this
                  linarith
                set μ : Measure (AVal n m) := ENNReal.ofReal p • Measure.dirac (xv b0) +
                  ENNReal.ofReal (1 - p) • Measure.dirac (xv b1) with hμ
                have hμP : IsProbabilityMeasure μ := by
                  constructor
                  simp only [hμ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                  rw [← ENNReal.ofReal_add hp0 (by linarith)]
                  simp
                have hint : ∀ f : AVal n m → ℝ, ∫ v, f v ∂μ = p * f (xv b0) + (1 - p) * f (xv b1) := by
                  intro f
                  rw [hμ, integral_add_measure, integral_smul_measure, integral_smul_measure,
                    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
                    ENNReal.toReal_ofReal (by linarith)]
                  · simp
                  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
                  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
                have hsupp : μ (↑({xv b0, xv b1} : Finset (AVal n m)))ᶜ = 0 := by
                  simp [hμ, Measure.dirac_apply]
                refine ⟨⟨μ, hμP⟩, ⟨{xv b0, xv b1}, hsupp⟩, ?_⟩
                intro N hN1 hN2
                have hNM : (N:ℝ) ≤ M := by
                  have : (0:ℝ) ≤ n := by positivity
                  linarith
                have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
                have hae1 : ∀ᵐ x ∂μ, x = xv b0 ∨ x = xv b1 := by
                  rw [ae_iff]
                  convert hsupp using 2
                  ext x; simp
                have hae : ∀ᵐ S ∂(Measure.pi fun _ : Fin N => μ), ∀ i, S i = xv b0 ∨ S i = xv b1 :=
                  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => μ) (i := i)).eventually hae1
                show ∀ᵐ S ∂(Measure.pi fun _ : Fin N => μ), _
                filter_upwards [hae] with S hS
                by_cases hex : ∃ i, S i = xv b0
                · obtain ⟨i1, hi1⟩ := hex
                  refine ⟨lamK b0, hlamK0 b0, ?_⟩
                  change ε < _ - ∫ v, amaProfit (fun _ => 0) tb (fun _ => 1) (lamK b0) (additiveVal v) ∂μ
                  rw [hint, key, key]
                  simp only [if_true, Ne.symm hb, if_false, mul_zero, add_zero]
                  have hsum : R ≤ ∑ i, amaProfit (fun _ => 0) tb (fun _ => 1) (lamK b0) (additiveVal (S i)) := by
                    have hnn : ∀ i, 0 ≤ amaProfit (fun _ => 0) tb (fun _ => 1) (lamK b0) (additiveVal (S i)) := by
                      intro i
                      rcases hS i with h | h <;> rw [h, key] <;> split_ifs <;> linarith
                    have := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i1)
                    rw [hi1, key] at this
                    simpa using this
                  have h2 : R / M ≤ (1 / (N:ℝ)) * ∑ i, amaProfit (fun _ => 0) tb (fun _ => 1) (lamK b0) (additiveVal (S i)) := by
                    rw [one_div_mul_eq_div]
                    calc R / M ≤ R / N := div_le_div_of_nonneg_left hR.le hN0 hNM
                      _ ≤ _ := div_le_div_of_nonneg_right hsum hN0.le
                  have h3 : R / M = 2 := by rw [hRdef]; field_simp
                  linarith
                · push Not at hex
                  have hall : ∀ i, S i = xv b1 := fun i => (hS i).resolve_left (hex i)
                  refine ⟨lamK b1, hlamK0 b1, ?_⟩
                  change ε < _ - ∫ v, amaProfit (fun _ => 0) tb (fun _ => 1) (lamK b1) (additiveVal v) ∂μ
                  rw [hint, key, key]
                  simp only [hall, key, if_true, hb, if_false, mul_zero, zero_add, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have : 1 / (N:ℝ) * (N * R) = R := by field_simp
                  rw [this]
                  nlinarith
