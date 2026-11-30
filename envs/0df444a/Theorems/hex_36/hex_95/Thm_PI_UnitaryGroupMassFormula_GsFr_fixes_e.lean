-- Prove2me | Theorems.hex_36.hex_95.Thm_PI_UnitaryGroupMassFormula_GsFr_fixes_e
-- name    : PI.UnitaryGroupMassFormula.GsFr.fixes_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:56:33.485706+00:00
-- url     : https://prove2.me/theorems/36950f26-40c6-509c-809c-3d71aa4f336b
-- title:
--   Gs Fr: fixes e
-- statement:
--   The Gs Fr construction uses the fixes e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PartEq.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PartEq.lean#L33-L37

import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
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

theorem PI.UnitaryGroupMassFormula.GsFr.fixes_e {s : B.Mat k r} {z : Fin (2 * r + k + 1) → ℂ} (hs : ∀ a, s *ᵥ fvec k r z a = fvec k r z a) :
    ∀ a : Fin r, s *ᵥ bvec (eI k r a) = bvec (eI k r a) := by sorry
