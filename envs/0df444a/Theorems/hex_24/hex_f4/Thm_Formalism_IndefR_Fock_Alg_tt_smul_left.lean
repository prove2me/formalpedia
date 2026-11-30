-- Prove2me | Theorems.hex_24.hex_f4.Thm_Formalism_IndefR_Fock_Alg_tt_smul_left
-- name    : Formalism.IndefR.Fock.Alg.tt_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:45:00.737151+00:00
-- url     : https://prove2.me/theorems/24f489b0-dab3-5043-aaf4-6ab19159ff3e
-- title:
--   Alg: tt smul left
-- statement:
--   The Alg construction uses the tt smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L440-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L440-L443

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Alg.tt_smul_left (GS : Matrix (Fin n) (Fin n) ℂ) (GT : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (z w : Matrix (Fin m) (Fin n) ℂ) : tt GS GT (c • z) w = c * tt GS GT z w := by sorry
