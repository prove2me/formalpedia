-- Prove2me | Theorems.hex_0f.hex_11.Thm_Formalism_IndefR_Fock_Alg_lpow_perm
-- name    : Formalism.IndefR.Fock.Alg.lpow_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:06.961524+00:00
-- url     : https://prove2.me/theorems/0f119ea4-4645-554b-95a4-d4c16a0189cd
-- title:
--   Alg: lpow perm
-- statement:
--   The Alg construction uses the lpow perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L52-L60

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
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}

theorem Formalism.IndefR.Fock.Alg.lpow_perm (h : IsCCR Sm aP aM) (hv : v ∈ Sm) {l l' : List ι} (hp : l.Perm l') :
    lpow aP l v = lpow aP l' v := by sorry
