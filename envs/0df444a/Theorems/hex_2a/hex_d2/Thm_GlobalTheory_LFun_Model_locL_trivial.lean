-- Prove2me | Theorems.hex_2a.hex_d2.Thm_GlobalTheory_LFun_Model_locL_trivial
-- name    : GlobalTheory.LFun.Model.locL_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:42.627003+00:00
-- url     : https://prove2.me/theorems/2ad2f7d4-2302-5d95-a7eb-746e5489a4a0
-- title:
--   Model: loc L trivial
-- statement:
--   The Model construction uses the loc L trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L156-L158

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

theorem GlobalTheory.LFun.Model.locL_trivial (s : ℂ) : locL (segFam (fun _ : HeightOneSpectrum (𝓞 E) => 1) n) w s =
    ∏ i ∈ Finset.range n, (1 - npow w (-(s - ((n : ℂ) - 1) / 2 + i)))⁻¹ := by sorry
