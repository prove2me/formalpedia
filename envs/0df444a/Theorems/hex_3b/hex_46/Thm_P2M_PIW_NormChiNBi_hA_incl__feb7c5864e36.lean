-- Prove2me | Theorems.hex_3b.hex_46.Thm_P2M_PIW_NormChiNBi_hA_incl__feb7c5864e36
-- name    : P2M_PIW_NormChiNBi_hA_incl__feb7c5864e36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:29.526285+00:00
-- url     : https://prove2.me/theorems/3b465091-f8cd-5519-a9d7-baef245611ad
-- title:
--   P2 M PIW Norm Chi NBi h A incl  feb7c5864e36: P2 M PIW Norm Chi NBi h A incl  feb7c5864e36
-- statement:
--   The P2 M PIW Norm Chi NBi h A incl  feb7c5864e36 construction uses the P2 M PIW Norm Chi NBi h A incl  feb7c5864e36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L103-L109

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

theorem P2M_PIW_NormChiNBi_hA_incl__feb7c5864e36 (x y : Fin I.n → I.E) :
    hA I (incl I x) (incl I y) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (Formalism.UG.hform (starRingEnd I.E) I.J x y) := by sorry

alias «PIW».«NormChiNBi».«hA_incl'» := P2M_PIW_NormChiNBi_hA_incl__feb7c5864e36
