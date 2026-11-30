-- Prove2me | Theorems.hex_20.hex_5c.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58
-- name    : P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:44.391829+00:00
-- url     : https://prove2.me/theorems/205cd0d3-3691-5e65-8a10-cda150f34c31
-- title:
--   P2 M PI Unitary Group Mass Formula Gs Fr om W  ne f3ea659a4e58: P2 M PI Unitary Group Mass Formula Gs Fr om W  ne f3ea659a4e58
-- statement:
--   The P2 M PI Unitary Group Mass Formula Gs Fr om W  ne f3ea659a4e58 construction uses the P2 M PI Unitary Group Mass Formula Gs Fr om W  ne f3ea659a4e58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L302-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L302-L321

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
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
variable {k r : ℕ}

theorem P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58 {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {y : B.Mat k r}
    (hy : y ∈ B.GV k r) (hG : 0 < Gf k r z z' y) : omW' k r z z' y ≠ 0 := by sorry

alias «PI».«UnitaryGroupMassFormula».«GsFr».«omW'_ne» := P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58
