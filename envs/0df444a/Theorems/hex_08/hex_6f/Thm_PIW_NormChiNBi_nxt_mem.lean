-- Prove2me | Theorems.hex_08.hex_6f.Thm_PIW_NormChiNBi_nxt_mem
-- name    : PIW.NormChiNBi.nxt_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:35.283256+00:00
-- url     : https://prove2.me/theorems/086f3416-2780-550a-92ea-0ed925717ed4
-- title:
--   Norm Chi NBi: nxt mem
-- statement:
--   The Norm Chi NBi construction uses the nxt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L258-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L258-L263

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PIW.NormChiNBi.nxt_mem {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (a : Fin D.R.rS) :
    nxt X.e0 X.z0 a ∈ X.B.I.Lf := by sorry
