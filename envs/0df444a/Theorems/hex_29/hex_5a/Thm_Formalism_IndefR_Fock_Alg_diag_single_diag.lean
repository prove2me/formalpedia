-- Prove2me | Theorems.hex_29.hex_5a.Thm_Formalism_IndefR_Fock_Alg_diag_single_diag
-- name    : Formalism.IndefR.Fock.Alg.diag_single_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:02.479817+00:00
-- url     : https://prove2.me/theorems/295ac7db-5dc3-54a7-aba1-690e3827c56d
-- title:
--   Alg: diag single diag
-- statement:
--   The Alg construction uses the diag single diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L419-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L419-L425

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

theorem Formalism.IndefR.Fock.Alg.diag_single_diag {p q r : ℕ} (d : Fin p → ℂ) (d' : Fin q → ℂ) (a : Fin p) (b : Fin q) (x : ℂ)
    (Y : Matrix (Fin q) (Fin r) ℂ) :
    diagonal d * (Matrix.single a b x * (diagonal d' * Y)) = Matrix.single a b (d a * x * d' b) * Y := by sorry
