-- Prove2me | Theorems.hex_05.hex_5c.Thm_OpenProblems_QEDM044Aux_symbolic_dynamics
-- name    : OpenProblems.QEDM044Aux.symbolic_dynamics
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T09:02:40.1775+00:00
-- url     : https://prove2.me/theorems/055c29ec-871f-5d6f-872b-8eb224f37c4c
-- title:
--   A two-symbol horseshoe for the double pendulum at every energy
-- statement:
--   This is the hard geometric ingredient of QED-M044, isolated as a child theorem.
--
--   For every energy $E > -3$ above the hanging rest state and every Hamiltonian flow
--   $\varphi$ of the equal-parameter planar double pendulum
--   $H=(\theta_1,\theta_2,p_1,p_2)$, there is $\varepsilon>0$ such that for every $n$
--   there is a coding map $x:\{0,1\}^n\to\{H=E\}$ into the energy level whose $2^n$
--   points have pairwise $\varepsilon$-separated orbit itineraries at the integer times
--   $k=0,\dots,n-1$, where separation is measured in the metric `dist4` (chordal on the
--   two angles, Euclidean on the two momenta). This is a two-symbol horseshoe for the
--   time-one map of the flow on each level set, the standard symbolic-dynamics witness
--   for positive topological entropy in Bowen's $(n,\varepsilon)$-separated-set
--   characterization. The present theorem is stated as an Open child because producing
--   the transverse homoclinic geometry for the double pendulum at every energy is the
--   research content of QED-M044 itself; the formal reduction of this child to positive
--   entropy is proved in the parent sketch.
-- source:
--   QED open problem QED-M044, https://floration.github.io/QED/#QED-M044 ; formalization notes in Definitions.Def_QED_M044 define Claim via Bowen's (T, epsilon)-separated-set characterization of topological entropy. The two-symbol coding statement is a formalization aid giving the standard horseshoe witness for that characterization, not a statement copied verbatim from the QED problem page.

import Mathlib
import Definitions.hex_a4.hex_54.Def_QED_M044

set_option autoImplicit false

namespace OpenProblems.QEDM044Aux

open OpenProblems.QEDM044

/-- A two-symbol horseshoe (symbolic coding) for the Hamiltonian flow of the double
pendulum on every energy level above the hanging rest state. -/
theorem symbolic_dynamics (E : ℝ) (hE : -3 < E) (φ : ℝ → State → State)
    (hφ : IsHamFlow φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ x : (Fin n → Bool) → State,
      (∀ w, H (x w) = E) ∧
      ∀ w w', w ≠ w' → ∃ k : ℕ, k < n ∧
        ε < dist4 (φ (k : ℝ) (x w)) (φ (k : ℝ) (x w')) := by sorry

end OpenProblems.QEDM044Aux
