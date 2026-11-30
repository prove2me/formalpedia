-- Prove2me | Theorems.hex_3f.hex_ed.Thm_GlobalTheory_LFun_Model_toCompl_surjective
-- name    : GlobalTheory.LFun.Model.toCompl_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:49.021903+00:00
-- url     : https://prove2.me/theorems/3fed2800-8731-58c2-9118-fb74424358af
-- title:
--   Model: to Compl surjective
-- statement:
--   The Model construction uses the to Compl surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L114-L120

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
open scoped TensorProduct

theorem GlobalTheory.LFun.Model.toCompl_surjective (h : w.under (𝓞 F) = v) : Function.Surjective (toCompl h) := by sorry
