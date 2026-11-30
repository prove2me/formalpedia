-- Prove2me | Theorems.hex_37.hex_47.Thm_PI_UnitaryGroupMassFormula_GsFr_gsSliceP_of_gf
-- name    : PI.UnitaryGroupMassFormula.GsFr.gsSliceP_of_gf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:37:58.676086+00:00
-- url     : https://prove2.me/theorems/37472d0d-b48c-498a-b76e-18299769b530
-- title:
--   Gs Fr: gs Slice P of gf
-- statement:
--   The Gs Fr construction uses the gs Slice P of gf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/IsotropicSubspaceEqPrimed.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/IsotropicSubspaceEqPrimed.lean#L78-L81

import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram

theorem PI.UnitaryGroupMassFormula.GsFr.gsSliceP_of_gf (hB : GfBase) (hS : GfSat) (hT : GfStab) (hL : GfLocal) : GsSliceP := by sorry
