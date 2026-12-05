-- Prove2me | Theorems.hex_2f.hex_34.Thm_P2M_GlobalTheory_InertValRestr_ramificationIdx__eq_one_of_isInertAt_fadf5d97e904
-- name    : P2M_GlobalTheory_InertValRestr_ramificationIdx__eq_one_of_isInertAt_fadf5d97e904
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:48:58.385108+00:00
-- url     : https://prove2.me/theorems/2f344d1c-a151-5e6d-a2b0-28819310bcbf
-- title:
--   P2 M Global Theory Inert Val Restr ramification Idx  eq one of is Inert At fadf5d97e904: P2 M Global Theory Inert Val Restr ramification Idx  eq one of is Inert At fadf5d97e904
-- statement:
--   The P2 M Global Theory Inert Val Restr ramification Idx  eq one of is Inert At fadf5d97e904 construction uses the P2 M Global Theory Inert Val Restr ramification Idx  eq one of is Inert At fadf5d97e904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgebraMapEqOfInertPlace.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgebraMapEqOfInertPlace.lean#L20-L27

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.InertValRestr

theorem P2M_GlobalTheory_InertValRestr_ramificationIdx__eq_one_of_isInertAt_fadf5d97e904 {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (hin : Formalism.UG.IsInertAt F E v w) : v.asIdeal.ramificationIdx' w.asIdeal = 1 := by sorry

alias «GlobalTheory».«InertValRestr».«ramificationIdx'_eq_one_of_isInertAt» := P2M_GlobalTheory_InertValRestr_ramificationIdx__eq_one_of_isInertAt_fadf5d97e904
