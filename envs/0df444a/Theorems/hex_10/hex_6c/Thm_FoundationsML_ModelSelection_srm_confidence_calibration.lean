-- Prove2me | Theorems.hex_10.hex_6c.Thm_FoundationsML_ModelSelection_srm_confidence_calibration
-- name    : FoundationsML.ModelSelection.srm_confidence_calibration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:15:19.377776+00:00
-- url     : https://prove2.me/theorems/106cd856-1e5a-4677-9f02-ab2982a28e2e
-- title:
--   SRM confidence calibration: $3e^{-m\varepsilon^2/2}=\delta$ for $\varepsilon=\sqrt{2\log(3/\delta)/m}$
-- statement:
--   Choice of the accuracy parameter in the structural risk minimization guarantee.
--
--   Let $m\ge1$ and $\delta\in(0,1)$, and put
--   $$\varepsilon=\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--   Then
--   $$3\,e^{-m\varepsilon^2/2}=\delta.$$
--
--   In the proof of Theorem 4.2 the failure probability is bounded by $2e^{-m\varepsilon^2/2}$ (union bound over the classes $H_k$, Eq. 4.5) plus $e^{-m\varepsilon^2/2}$ (Hoeffding's inequality for the comparison hypothesis), $3e^{-m\varepsilon^2/2}$ in total. Setting this equal to $\delta$ and solving for $\varepsilon$ gives the term $\sqrt{2\log(3/\delta)/m}$ in the statement of the theorem. The condition $\delta<1$ ensures $\log(3/\delta)\ge0$, so the square root is well defined.
--
--   **Formalization Note.** $\log$ is the natural logarithm and $m$ is a natural number cast to $\mathbb R$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (setting the failure probability 3 exp(-m eps^2/2) to delta)

import Mathlib

namespace FoundationsML.ModelSelection

/-- Calibration of the accuracy in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 67): with `ε = sqrt(2 log(3/δ)/m)` the total
failure probability `3 exp(-m ε²/2)` equals `δ`. -/
theorem srm_confidence_calibration (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    3 * Real.exp (-((m : ℝ) * Real.sqrt (2 * Real.log (3 / δ) / m) ^ 2 / 2)) = δ := by sorry

end FoundationsML.ModelSelection
