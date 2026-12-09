-- Prove2me | Theorems.hex_37.hex_92.Thm_Noba2021_Bridges_firstPositivePoissonAtomPath
-- name    : Noba2021.Bridges.firstPositivePoissonAtomPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:55.639758+00:00
-- url     : https://prove2.me/theorems/3792bf89-9f50-58fd-99c6-fe70174ac2cb
-- title:
--   First strictly positive Poisson jump and its mark
-- statement:
--   Identify on each simple positive atomic path the first count and integral arrival, its actual mark, and the zero process strictly before it.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a5.hex_0b.Thm_Noba2021_Bridges_locallyFiniteFirstMarkedAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.firstPositivePoissonAtomPath (A : Set (ℝ≥0 × ℝ))
    (hpos : ∀ a∈A, 0<a.1 ∧ 0<a.2) (hs : Set.InjOn Prod.fst A)
    (hLocal : ∀ t : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p∈A ∧ p.1≤t}) :
    let N := Measure.sum (fun a : A => Measure.dirac a.val)
    let C (t : ℝ≥0) (B : Set ℝ) := ⌊(N (Ioc 0 t ×ˢ B)).toReal⌋₊
    let J (t : ℝ≥0) := ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ), p.2 ∂N
    let τ := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C t univ})
    τ=sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0<t ∧ 0<J t}) ∧
    (τ ≠ ⊤ → ∃ z : ℝ, 0<z ∧ J (τ.untopD 0)=z ∧ 0<C (τ.untopD 0) {z}) ∧
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ → J t=0) := by sorry
