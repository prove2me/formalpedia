-- Prove2me | solution 1 for SecSampling.Supplement.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:03:44.470554+00:00
-- url     : https://prove2.me/submissions/0830dce0-763d-4ad3-8be1-9caa9adeed8e

import Definitions.hex_a4.hex_8f.Def_SecSampling_Supplement_ROSp

open Filter Set

open SecSampling
open SecSampling.Supplement

/-- **Lemma 2** (Correa, Cristi, Feuilloley, Oosterwijk & Tsigonias-Dimitriadis,
*The Secretary Problem with Independent Sampling*, arXiv:2011.07869v1, p.12, PDF p.13;
proof p.27, PDF p.28). For any admissible threshold sequence and sampling probability in
`[0,1)`, the success probability of `ALG_t` in ROSp is non-increasing with the instance size.

**Formalization Note.** `t 0` is the paper's `t₁`. The probability is evaluated on the canonical
injective values; ordinality and a uniform random order make it independent of the chosen
injective values. “Decreases” is read weakly: whenever `m ≤ n`, the size-`n` probability is
at most the size-`m` probability. -/
theorem solution (t : ℕ → ℝ) (ht : IsAdmissible t) (p : ℝ) (hp : p ∈ Ico (0 : ℝ) 1) :
    ∀ ⦃m n : ℕ⦄, m ≤ n → algTSizeProb p t n ≤ algTSizeProb p t m := by
      have key : ∀ n : ℕ, algTSizeProb p t (n+1) ≤ algTSizeProb p t n := by
        intro n
        have hacc : ∀ (τ : Fin (n+1) → ℝ) (i : Fin n),
            ALGTAcceptable p t (canonicalValues (n+1)) τ i.succ ↔
              ALGTAcceptable p t (canonicalValues n) (fun j => τ j.succ) i := by
          intro τ i
          have hcard : ((arrivalSample p τ).filter
                (fun j => canonicalValues (n+1) i.succ < canonicalValues (n+1) j)).card =
              ((arrivalSample p (fun j => τ j.succ)).filter
                (fun j => canonicalValues n i < canonicalValues n j)).card := by
            rw [arrivalSample, arrivalSample, Finset.filter_filter, Finset.filter_filter,
              Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
            simp [canonicalValues]
            intro _; positivity
          have hrun : (∀ j : Fin (n+1), p ≤ τ j → arrivesBefore τ j i.succ →
                canonicalValues (n+1) j ≤ canonicalValues (n+1) i.succ) ↔
              (∀ j : Fin n, p ≤ τ j.succ → arrivesBefore (fun j => τ j.succ) j i →
                canonicalValues n j ≤ canonicalValues n i) := by
            rw [Fin.forall_fin_succ]
            simp [canonicalValues, arrivesBefore, Fin.succ_lt_succ_iff]
            exact fun _ _ _ => by positivity
          unfold ALGTAcceptable
          rw [hcard, hrun]
        have hpt : ∀ τ : Fin (n+1) → ℝ, ALGTWins p t (canonicalValues (n+1)) τ →
            ALGTWins p t (canonicalValues n) (fun j => τ j.succ) := by
          intro τ h
          rcases h with h | ⟨i, hi1, hi2, hi3, hi4⟩
          · left; intro i; exact h i.succ
          · cases i using Fin.cases with
            | zero =>
              left; intro j
              by_contra hj; rw [not_lt] at hj
              have := hi2 j.succ hj
              simp [canonicalValues] at this
              linarith
            | succ i =>
              right
              refine ⟨i, hi1, ?_, (hacc τ i).1 hi3, ?_⟩
              · intro j hj; have := hi2 j.succ hj; simpa [canonicalValues] using this
              · intro j hj hacj
                exact hi4 j.succ (by simpa [arrivesBefore, Fin.succ_lt_succ_iff] using hj)
                  ((hacc τ j).2 hacj)
        have hmeas : (arrivalLaw (n+1)) {τ | ALGTWins p t (canonicalValues n) (fun j => τ j.succ)}
            = (arrivalLaw n) {τ | ALGTWins p t (canonicalValues n) τ} := by
          have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (n+1) => MeasureTheory.volume.restrict (Icc (0:ℝ) 1)) 0
          have hset : {τ : Fin (n+1) → ℝ | ALGTWins p t (canonicalValues n) (fun j => τ j.succ)} =
              (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) ⁻¹'
                (univ ×ˢ {τ | ALGTWins p t (canonicalValues n) τ}) := by
            ext τ
            simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
            exact Iff.rfl
          rw [hset, arrivalLaw, hmp.measure_preimage_equiv, MeasureTheory.Measure.prod_prod]
          simp [arrivalLaw]
        unfold algTSizeProb algTSuccessProb
        calc _ ≤ (arrivalLaw (n+1)).real
              {τ | ALGTWins p t (canonicalValues n) (fun j => τ j.succ)} :=
              MeasureTheory.measureReal_mono (fun τ h => hpt τ h) (by
                have hu : arrivalLaw (n+1) univ ≠ ⊤ := by
                  rw [arrivalLaw, MeasureTheory.Measure.pi_univ]
                  simp
                exact ne_top_of_le_ne_top hu (MeasureTheory.measure_mono (subset_univ _)))
          _ = _ := by simp only [MeasureTheory.measureReal_def, hmeas]
      intro m n hmn
      induction hmn with
      | refl => exact le_refl _
      | step h ih => exact (key _).trans ih
