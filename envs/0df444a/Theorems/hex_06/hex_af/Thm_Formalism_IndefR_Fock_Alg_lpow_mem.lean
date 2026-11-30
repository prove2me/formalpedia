-- Prove2me | Theorems.hex_06.hex_af.Thm_Formalism_IndefR_Fock_Alg_lpow_mem
-- name    : Formalism.IndefR.Fock.Alg.lpow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:44:02.679049+00:00
-- url     : https://prove2.me/theorems/06afc0cf-1506-51f3-b9f4-5ded2baa9f70
-- title:
--   Alg: lpow mem
-- statement:
--   The Alg construction uses the lpow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L48-L50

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

theorem Formalism.IndefR.Fock.Alg.lpow_mem (h : IsCCR Sm aP aM) (hv : v ∈ Sm) : ∀ l : List ι, lpow aP l v ∈ Sm
  := by sorry
