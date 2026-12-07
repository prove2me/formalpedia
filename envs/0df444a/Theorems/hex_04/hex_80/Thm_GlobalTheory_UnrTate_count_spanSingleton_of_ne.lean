-- Prove2me | Theorems.hex_04.hex_80.Thm_GlobalTheory_UnrTate_count_spanSingleton_of_ne
-- name    : GlobalTheory.UnrTate.count_spanSingleton_of_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:17.53176+00:00
-- url     : https://prove2.me/theorems/0480475f-2fd4-544f-82d7-1a31bdd2209f
-- title:
--   Unr Tate: count span Singleton of ne
-- statement:
--   The Unr Tate construction uses the count span Singleton of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L15-L30

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrder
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

theorem GlobalTheory.UnrTate.count_spanSingleton_of_ne (w : HeightOneSpectrum (𝓞 E)) {a : E} (ha : a ≠ 0) :
    FractionalIdeal.count E w (FractionalIdeal.spanSingleton (𝓞 E)⁰ a) = -WithZero.log (w.valuation E a) := by sorry
