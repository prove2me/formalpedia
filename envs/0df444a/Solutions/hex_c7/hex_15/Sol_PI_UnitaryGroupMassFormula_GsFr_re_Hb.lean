-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.re_Hb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:17.339515+00:00
-- url     : https://prove2.me/submissions/011d0b35-8c66-4f85-809c-eb791cc6b2f5

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (k : ℕ) (u : Fin (k + 1) → ℂ) :
    (herm (Hb k) u u).re = (∑ i : Fin k, Complex.normSq (u i.castSucc)) - Complex.normSq (u (Fin.last k)) := by
  have hne : ∀ i : Fin k, (Fin.castSucc i = Fin.last k) = False :=
    fun i => eq_false (ne_of_lt (Fin.castSucc_lt_last i))
  simp [herm, Hb, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_castSucc, Complex.re_sum,
    Complex.normSq_apply, hne] <;> ring
end PI.UnitaryGroupMassFormula.GsFr
