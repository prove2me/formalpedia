-- Prove2me | Theorems.hex_2e.hex_aa.Thm_FoundationsML_MultiClass_rlsc_asymptotic_discriminant_sqrt_claim
-- name    : FoundationsML.MultiClass.rlsc_asymptotic_discriminant_sqrt_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:45.606314+00:00
-- url     : https://prove2.me/theorems/2eaa54ec-a679-56f4-9c98-6c4e5ca85547
-- title:
--   RLSC asymptotic discriminant $\frac{\sqrt p-\sqrt{1-p}}{\sqrt p+\sqrt{1-p}}$ minimizes the square-loss conditional risk, as printed (Rifkin–Klautau, Sec. 3.1.2; false)
-- statement:
--   This records the displayed formula of Rifkin and Klautau, *In Defense of One-Vs-All Classification* (JMLR 2004), Section 3.1.2, p. 111, for the asymptotic discrimination function of regularized least-squares classification, exactly as printed. **The statement is false.**
--
--   For the square loss $V(f,y)=(y-f)^2$ and a conditional class probability $p\in(0,1)$ of $y=+1$, the paper specializes Lin's formula (valid for the loss $|y-f|^q$ with exponent $1/(q-1)$) using the exponent $\tfrac12$ and asserts that the minimizer of the conditional risk is
--
--   $$
--   R(p)=\frac{\sqrt p-\sqrt{1-p}}{\sqrt p+\sqrt{1-p}} .
--   $$
--
--   The claim is that for every $p\in(0,1)$ and every $g\in\mathbb R$,
--
--   $$
--   p\,(1-R(p))^2+(1-p)\,(-1-R(p))^2\;\le\;p\,(1-g)^2+(1-p)\,(-1-g)^2 .
--   $$
--
--   For $q=2$ the exponent $1/(q-1)$ equals $1$, not $\tfrac12$, so the correct minimizer is $\frac{p-(1-p)}{p+(1-p)}=2p-1$; the corrected general statement is [lin_q_loss_conditional_risk_minimizer](FoundationsML.MultiClass.lin_q_loss_conditional_risk_minimizer). Since the square-root formula is still a strictly increasing function of $p$, the paper's subsequent conclusion (one-vs-all RLSC ranks classes by conditional probability) is unaffected.
-- source:
--   Rifkin and Klautau, In Defense of One-Vs-All Classification, JMLR 5 (2004) 101-141, https://www.jmlr.org/papers/volume5/rifkin04a/rifkin04a.pdf, Section 3.1.2, p. 111, second displayed formula (asymptotic discrimination function of RLSC with exponent 1/2)

import Mathlib

namespace FoundationsML.MultiClass

theorem rlsc_asymptotic_discriminant_sqrt_claim (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (g : ℝ) :
    let R : ℝ := (Real.sqrt p - Real.sqrt (1 - p)) / (Real.sqrt p + Real.sqrt (1 - p))
    p * (1 - R) ^ 2 + (1 - p) * ((-1) - R) ^ 2 ≤ p * (1 - g) ^ 2 + (1 - p) * ((-1) - g) ^ 2 := by sorry

end FoundationsML.MultiClass
