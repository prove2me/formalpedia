-- Prove2me | Theorems.hex_3f.hex_a5.Thm_LiCriterion_li_criterion_equiv
-- name    : LiCriterion.li_criterion_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:06:38.567372+00:00
-- url     : https://prove2.me/theorems/3fa5f17e-1b29-5d97-9a7f-3825d4f04fd6
-- title:
--   Li Criterion: li criterion equiv
-- statement:
--   **Li's Criterion**: The Riemann Hypothesis is equivalent to the positivity
--   of all Li coefficients λₙ (here expressed as Taylor coefficients of ξ).
--
--   Uses the internally derived sum formula route.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2230-L2235
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2230-L2235

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.li_criterion_equiv
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    ((∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by sorry
