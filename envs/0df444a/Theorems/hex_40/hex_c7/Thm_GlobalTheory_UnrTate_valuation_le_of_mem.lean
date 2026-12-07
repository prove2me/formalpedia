-- Prove2me | Theorems.hex_40.hex_c7.Thm_GlobalTheory_UnrTate_valuation_le_of_mem
-- name    : GlobalTheory.UnrTate.valuation_le_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:29.722924+00:00
-- url     : https://prove2.me/theorems/40c7ea2b-b7ef-525d-85c8-c81453291fed
-- title:
--   Unr Tate: valuation le of mem
-- statement:
--   The Unr Tate construction uses the valuation le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L43-L52

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.valuation_le_of_mem (w : HeightOneSpectrum (𝓞 E)) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {y : E} (hy : y ∈ 𝔞) :
    w.valuation E y ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞) := by sorry
