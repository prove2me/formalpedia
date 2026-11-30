-- Prove2me | Theorems.hex_41.hex_94.Thm_Formalism_IndefR_Fock_Alg_tt_swap
-- name    : Formalism.IndefR.Fock.Alg.tt_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:55.122129+00:00
-- url     : https://prove2.me/theorems/41942a95-bf94-5abe-aa93-db5793d33976
-- title:
--   Alg: tt swap
-- statement:
--   The Alg construction uses the tt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L467-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L467-L476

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

theorem Formalism.IndefR.Fock.Alg.tt_swap {GS sS : Matrix (Fin n) (Fin n) ℂ} {GT sT : Matrix (Fin m) (Fin m) ℂ}
    (hS3 : GS⁻¹ * sSᴴ = sS * GS⁻¹) (hT1 : sTᴴ * GT = GT * sT) (z w : Matrix (Fin m) (Fin n) ℂ) :
    tt GS GT z (sT * w * sS) = tt GS GT (sT * z * sS) w := by sorry
