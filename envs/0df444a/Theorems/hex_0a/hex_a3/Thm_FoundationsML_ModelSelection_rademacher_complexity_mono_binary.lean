-- Prove2me | Theorems.hex_0a.hex_a3.Thm_FoundationsML_ModelSelection_rademacher_complexity_mono_binary
-- name    : FoundationsML.ModelSelection.rademacher_complexity_mono_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:14.403944+00:00
-- url     : https://prove2.me/theorems/0aa3c589-7a2a-5176-91a5-3bb04c112b49
-- title:
--   Rademacher complexity is monotone under inclusion (binary classes)
-- statement:
--   Monotonicity of the Rademacher complexity with respect to inclusion of hypothesis classes.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $m\in\mathbb N$, and let $H\subseteq H'$ be sets of $\{-1,+1\}$-valued functions on $X$ with $H$ nonempty. Assume that the empirical Rademacher complexities $S\mapsto\widehat{\mathfrak R}_S(H)$ and $S\mapsto\widehat{\mathfrak R}_S(H')$ are measurable functions of the sample. Then
--   $$\mathfrak R_m(H)\le\mathfrak R_m(H').$$
--
--   In structural risk minimization (Section 4.3) the hypothesis sets are nested, $H_1\subseteq H_2\subseteq\cdots$, so their complexities increase: $\mathfrak R_m(H_k)\le\mathfrak R_m(H_{k+1})$. This is the trade-off SRM balances against the decreasing empirical error. The measurability assumption is exactly the hypothesis `hHk_sup` of the SRM statements.
--
--   **Formalization Note.** Without measurability, the Bochner integral defining $\mathfrak R_m$ could be $0$ for a non-measurable integrand, so measurability of the two empirical complexities is assumed explicitly. They take values in $[0,1]$, which makes them integrable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 3.1-3.2 (pp. 30-31); nested hypothesis sets in SRM, Section 4.3, p. 66 (Figure 4.3)

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Monotonicity of the Rademacher complexity under inclusion, for `{−1,+1}`-valued classes with
measurable empirical complexity (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Definition 3.2; for nested SRM families `H_k ⊆ H_{k+1}` it gives
`R_m(H_k) ≤ R_m(H_{k+1})`, Section 4.3, p. 66). -/
theorem rademacher_complexity_mono_binary {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (m : ℕ) (H H' : Set (X → ℝ)) (hsub : H ⊆ H') (hne : H.Nonempty)
    (hH' : ∀ h ∈ H', ∀ x, h x = 1 ∨ h x = -1)
    (hmeas : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H S))
    (hmeas' : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H' S)) :
    RademacherComplexity D H m ≤ RademacherComplexity D H' m := by sorry

end FoundationsML.ModelSelection
