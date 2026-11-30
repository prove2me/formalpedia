-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.Hb_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:21.44539+00:00
-- url     : https://prove2.me/submissions/b7c5aa00-6199-4e5f-aeed-d11cd918a51b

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
theorem _root_.solution (k : ℕ) : (Hb k)ᴴ = Hb k := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Hb, Matrix.conjTranspose_apply]
    try (split_ifs <;> simp)
  · simp [Hb, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]
end PI.UnitaryGroupMassFormula.GsFr
