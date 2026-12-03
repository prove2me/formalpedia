-- Prove2me | Theorems.hex_29.hex_20.Thm_PIW_NormChiNBi_hA_smul_right
-- name    : PIW.NormChiNBi.hA_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:46.499942+00:00
-- url     : https://prove2.me/theorems/29204a99-e696-55a5-a68d-ea218d509a4a
-- title:
--   Norm Chi NBi: h A smul right
-- statement:
--   The Norm Chi NBi construction uses the h A smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L73-L75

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
variable (I : AutInst)

theorem PIW.NormChiNBi.hA_smul_right (c : I.E ⊗[I.F] Af I.F) (x y : VA I) : hA I x (c • y) = c * hA I x y := by sorry
