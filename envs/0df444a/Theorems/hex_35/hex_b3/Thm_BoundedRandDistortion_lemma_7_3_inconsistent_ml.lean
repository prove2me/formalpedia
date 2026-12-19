-- Prove2me | Theorems.hex_35.hex_b3.Thm_BoundedRandDistortion_lemma_7_3_inconsistent_ml
-- name    : BoundedRandDistortion.lemma_7_3_inconsistent_ml
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:20.978587+00:00
-- url     : https://prove2.me/theorems/35b31ef0-c91d-501d-8bf4-2d3228649bc7
-- title:
--   Lemma 7.3 — on inconsistent biased metrics, $\varepsilon^2$-RepApx Maximal Lotteries have distortion at most $3+28\varepsilon-2\alpha\tilde\beta$
-- statement:
--   Let $\alpha,\tilde\beta\ge0$ and $0\le\varepsilon<1/\sqrt{10}$. For every biased metric that is not strongly $(\alpha,\frac12+\tilde\beta)$-consistent and every $\varepsilon^2$-RepApx Maximal Lottery $D$: $\sum_jD(j)\mathrm{SC}(j)\le(3+28\varepsilon-2\alpha\tilde\beta)\,\mathrm{SC}(i^*)$ under that biased metric.
--
--   Differences from the source:
--   - reading: α, β̃ unrestricted → 0 ≤ α and 0 ≤ β̃; reason: Section 7 treats them as nonnegative parameters; for α, β̃ < 0 the term −2αβ̃ is negative while the hypothesis holds trivially (a = b), so a sign is needed
--   - reading: ε < 1/√10 → 0 ≤ ε < 1/√10; reason: as in Theorem 5.1
--   - encoding: metric distortion at most c (for the given biased metric) → ∑_j D(j) SC(j) ≤ c · SC(i*) for the biased social costs; reason: the proof (via Theorem 2.8 for one biased metric) bounds exactly this ratio
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Lemma 7.3, p. 32 (PDF 34)

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 7.3 (PDF p. 34). Let `α, β̃ ≥ 0` and a biased metric that is not strongly
`(α, 1/2 + β̃)`-consistent. If `0 ≤ ε < 1/√10`, then every `ε²`-RepApx Maximal Lottery `D` has
distortion at most `3 + 28ε − 2αβ̃` on this biased metric: `∑_j D(j) SC(j) ≤ (3 + 28ε − 2αβ̃) SC(i*)`. -/
theorem lemma_7_3_inconsistent_ml {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α βt : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ βt)
    (hB : ¬ IsStronglyConsistent E B α (1 / 2 + βt)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / Real.sqrt 10) (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    BiasedDistortionAtMost E B D (3 + 28 * ε - 2 * α * βt) := by sorry

end BoundedRandDistortion
