-- Prove2me | Theorems.hex_21.hex_31.Thm_Formalism_L2_SG_PtCell_mono_mul_apply
-- name    : Formalism.L2.SG.PtCell.mono_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:50:37.20904+00:00
-- url     : https://prove2.me/theorems/2131d381-421c-4e24-a7fb-28f1e60aeb41
-- title:
--   Pt Cell: mono mul apply
-- statement:
--   The Pt Cell construction uses the mono mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L100-L106

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.SG.PtCell.mono_mul_apply (A : Matrix (Fin N) (Fin N) K) (π : Fin N → Fin N) (c : Fin N → K) (a b : Fin N) :
    (mono π c * A) a b = c a * A (π a) b := by sorry
