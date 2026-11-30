-- Prove2me | Theorems.hex_47.hex_2e.Thm_GlobalTheory_LFun_Model_not_hasParam_id
-- name    : GlobalTheory.LFun.Model.not_hasParam_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:54.813755+00:00
-- url     : https://prove2.me/theorems/472e2024-0afe-5bdb-a63d-325d37dd2c4f
-- title:
--   Model: not has Param id
-- statement:
--   The Model construction uses the not has Param id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L127-L136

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {h : w.under (𝓞 F) = v}

theorem GlobalTheory.LFun.Model.not_hasParam_id (hw : IsInertAt F E v w) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GLoc (AlgHom.id F E) J v) V) (B : Multiset ℂˣ) :
    ¬ HasParam (AlgHom.id F E) J L h ρ B := by sorry
