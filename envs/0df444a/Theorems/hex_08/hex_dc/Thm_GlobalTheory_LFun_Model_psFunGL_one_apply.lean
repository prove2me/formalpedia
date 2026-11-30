-- Prove2me | Theorems.hex_08.hex_dc.Thm_GlobalTheory_LFun_Model_psFunGL_one_apply
-- name    : GlobalTheory.LFun.Model.psFunGL_one_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:20.268423+00:00
-- url     : https://prove2.me/theorems/08dc1028-0376-551d-9e2c-09ae7e406772
-- title:
--   Model: ps Fun GL one apply
-- statement:
--   The Model construction uses the ps Fun GL one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L55-L67

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Model
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)

theorem GlobalTheory.LFun.Model.psFunGL_one_apply (a : ℂˣ) (t : GL (Fin 1) (w.adicCompletion E)) (ht : IsUnifV E w (t.1 0 0))
    (φ : psSpaceGL w (fun _ : Fin 1 => a)) :
    HasSatGL w (psFunGL w fun _ : Fin 1 => a) {a} ∧ psFunGL w (fun _ : Fin 1 => a) t φ = (a : ℂ) • φ := by sorry
