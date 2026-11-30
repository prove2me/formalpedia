-- Prove2me | Theorems.hex_03.hex_f2.Thm_FoundationsML_ModelSelection_erm_expected_error_sandwich_strict_example
-- name    : FoundationsML.ModelSelection.erm_expected_error_sandwich_strict_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:39.620692+00:00
-- url     : https://prove2.me/theorems/03f27c58-b76f-5ff5-b486-6a704c2e8d7b
-- title:
--   Exercise 4.1: both inequalities in (4.13) can be strict
-- statement:
--   The two inequalities of Exercise 4.1 can both be strict.
--
--   Exercise 4.1 asks to show that, for any hypothesis set $H$ and any empirical risk minimizer $h^{\mathrm{ERM}}_S$,
--   $$\mathbb E_{S\sim D^m}\big[\widehat R_S(h^{\mathrm{ERM}}_S)\big]\le\inf_{h\in H}R(h)\le\mathbb E_{S\sim D^m}\big[R(h^{\mathrm{ERM}}_S)\big].\tag{4.13}$$
--
--   This theorem gives an instance in which both inequalities are strict. Let $\mathcal X=\{\mathrm{true},\mathrm{false}\}$ with $D(\mathrm{true})=\frac23$, let the target be $c=\mathrm{id}$, and let $H=\{h_{\mathrm{true}},h_{\mathrm{false}}\}$ consist of the two constant classifiers. Take samples of size $m=1$, and let the empirical risk minimizer predict the label of the single sample point, $h^{\mathrm{ERM}}_S\equiv S_1$. Then:
--
--   1. $h^{\mathrm{ERM}}_S\in H$ and it minimizes the empirical error over $H$;
--   2. $\mathbb E_S[\widehat R_S(h^{\mathrm{ERM}}_S)]=0<\frac13=\inf_{h\in H}R(h)$;
--   3. $\inf_{h\in H}R(h)=\frac13<\frac49=\mathbb E_S[R(h^{\mathrm{ERM}}_S)]$.
--
--   The empirical error of ERM is optimistically biased, and its true error is pessimistically biased relative to the best-in-class error. Both gaps are genuine, which is why Section 4.2 must bound the estimation error separately.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Exercise 4.1, eq. (4.13), p. 78

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Both inequalities of Exercise 4.1 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Exercise 4.1, eq. (4.13), p. 78) can be strict: for `X = Bool` with
`P(true) = 2/3`, target `c = id`, the two constant classifiers, and `m = 1`,
`E[R̂_S(h_S^ERM)] = 0 < 1/3 = inf_{h∈H} R(h) < 4/9 = E[R(h_S^ERM)]`. -/
theorem erm_expected_error_sandwich_strict_example :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D) (c : Bool → Bool) (H : Set (Bool → Bool))
      (hERM : (Fin 1 → Bool) → (Bool → Bool)),
      (∀ S, hERM S ∈ H) ∧
      (∀ S, ∀ h ∈ H, EmpiricalError S c (hERM S) ≤ EmpiricalError S c h) ∧
      ∫ S, EmpiricalError S c (hERM S) ∂(Measure.pi (fun _ : Fin 1 => D)) <
        sInf (GeneralizationError D c '' H) ∧
      sInf (GeneralizationError D c '' H) <
        ∫ S, GeneralizationError D c (hERM S) ∂(Measure.pi (fun _ : Fin 1 => D)) := by sorry

end FoundationsML.ModelSelection
