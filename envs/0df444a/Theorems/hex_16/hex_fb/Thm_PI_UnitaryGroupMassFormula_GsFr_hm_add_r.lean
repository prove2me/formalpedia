-- Prove2me | Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
-- name    : PI.UnitaryGroupMassFormula.GsFr.hm_add_r
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:34.809254+00:00
-- url     : https://prove2.me/theorems/16fb3d3f-3be4-5a25-8854-8a811a51d186
-- title:
--   Gs Fr: hm add r
-- statement:
--   The Gs Fr construction uses the hm add r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L24-L25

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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem PI.UnitaryGroupMassFormula.GsFr.hm_add_r (x w w' : Fin m → ℂ) : herm H x (w + w') = herm H x w + herm H x w' := by sorry
