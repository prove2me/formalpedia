-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.apolar_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:26.779152+00:00
-- url     : https://prove2.me/submissions/02fe0365-bc1c-4005-889e-65cbdc2c5fe9

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
omit [DecidableEq V]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (P : MvPolynomial V ℝ) (m : V →₀ ℕ) (c : ℝ) :
    apolar P (monomial m c) = c * ((∏ x, ((m x).factorial : ℝ)) * P.coeff m) := by
  have h : (monomial m c : MvPolynomial V ℝ) = c • basisMonomials V ℝ m := by
    simp [smul_monomial]
  rw [h, map_smul, apolar, Module.Basis.constr_basis, smul_eq_mul]
end GlobalTheory.FlagFormDeg
