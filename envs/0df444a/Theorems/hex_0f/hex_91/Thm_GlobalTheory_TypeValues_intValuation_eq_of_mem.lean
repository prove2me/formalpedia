-- Prove2me | Theorems.hex_0f.hex_91.Thm_GlobalTheory_TypeValues_intValuation_eq_of_mem
-- name    : GlobalTheory.TypeValues.intValuation_eq_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:38.352151+00:00
-- url     : https://prove2.me/theorems/0f914a3f-5e8e-585c-809b-b2470d6ce45a
-- title:
--   Type Values: int Valuation eq of mem
-- statement:
--   The Type Values construction uses the int Valuation eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L90-L99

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

theorem GlobalTheory.TypeValues.intValuation_eq_of_mem {v : HeightOneSpectrum (𝓞 L)} {a : 𝓞 L} (h1 : a ∈ v.asIdeal) (h2 : a ∉ v.asIdeal ^ 2) :
    v.intValuation a = WithZero.exp (-1 : ℤ) := by sorry
