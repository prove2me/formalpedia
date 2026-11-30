-- Prove2me | Theorems.hex_32.hex_84.Thm_P2M_PI_MirrorSection__eI_val_cc1cf8fbf946
-- name    : P2M_PI_MirrorSection__eI_val_cc1cf8fbf946
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:10.347468+00:00
-- url     : https://prove2.me/theorems/32842391-db38-4c12-b83c-494c2399dfc2
-- title:
--   P2 M PI Mirror Section  e I val cc1cf8fbf946: P2 M PI Mirror Section  e I val cc1cf8fbf946
-- statement:
--   The P2 M PI Mirror Section  e I val cc1cf8fbf946 construction uses the P2 M PI Mirror Section  e I val cc1cf8fbf946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MirrorDecomposition/HpkRowEsI.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MirrorDecomposition/HpkRowEsI.lean#L70-L70

import Mathlib
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_17.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_HpkRowEsI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.MirrorSection₂
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
variable {k r : ℕ}

theorem P2M_PI_MirrorSection__eI_val_cc1cf8fbf946 (a : Fin r) : (eI k r a).val = a.val := by sorry

alias «PI».«MirrorSection₂».«eI_val» := P2M_PI_MirrorSection__eI_val_cc1cf8fbf946
