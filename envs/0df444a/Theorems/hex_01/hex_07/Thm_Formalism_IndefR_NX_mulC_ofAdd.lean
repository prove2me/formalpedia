-- Prove2me | Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
-- name    : Formalism.IndefR.NX.mulC_ofAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:46:16.164889+00:00
-- url     : https://prove2.me/theorems/01079b5c-18f0-5b5f-99af-6e99ec52a047
-- title:
--   NX: mul C of Add
-- statement:
--   The NX construction uses the mul C of Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L14-L15

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX

theorem Formalism.IndefR.NX.mulC_ofAdd {q : ℕ} (c z : ZMod q) :
    mulC c (Multiplicative.ofAdd z) = Multiplicative.ofAdd (c * z) := by sorry

attribute [defeq] Formalism.IndefR.NX.mulC_ofAdd
