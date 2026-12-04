-- Prove2me | Theorems.hex_32.hex_ce.Thm_PIW_NormChiNBi_hA_inAt_right
-- name    : PIW.NormChiNBi.hA_inAt_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:37.036068+00:00
-- url     : https://prove2.me/theorems/32ceb67d-e4f6-5984-9592-5843bb532379
-- title:
--   Norm Chi NBi: h A in At right
-- statement:
--   The Norm Chi NBi construction uses the h A in At right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L194-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L194-L202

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

theorem PIW.NormChiNBi.hA_inAt_right {g : ℕ} {δ w : VA I} (hδ : InAt I g g δ) (hw : w ∈ I.Lf) (hδL : δ ∈ I.Lf) :
    ∃ t ∈ IntAf I.F I.E, hA I w δ = (g : I.E ⊗[I.F] Af I.F) * t := by sorry
