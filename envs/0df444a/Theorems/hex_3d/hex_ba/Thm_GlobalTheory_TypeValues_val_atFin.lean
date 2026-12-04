-- Prove2me | Theorems.hex_3d.hex_ba.Thm_GlobalTheory_TypeValues_val_atFin
-- name    : GlobalTheory.TypeValues.val_atFin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:33:54.634222+00:00
-- url     : https://prove2.me/theorems/3dbacbb5-a598-5c3b-8e39-abf4b899aab9
-- title:
--   Type Values: val at Fin
-- statement:
--   The Type Values construction uses the val at Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L38-L43

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.TypeValues.val_atFin (v : HeightOneSpectrum (𝓞 L)) (k : Lˣ) (a : 𝓞 L) (hk : (k : L) = a) :
    Valued.v ((atFin v k : (v.adicCompletion L)ˣ) : v.adicCompletion L) = v.intValuation a := by sorry
