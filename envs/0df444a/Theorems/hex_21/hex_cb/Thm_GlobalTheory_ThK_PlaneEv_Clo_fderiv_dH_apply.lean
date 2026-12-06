-- Prove2me | Theorems.hex_21.hex_cb.Thm_GlobalTheory_ThK_PlaneEv_Clo_fderiv_dH_apply
-- name    : GlobalTheory.ThK.PlaneEv.Clo.fderiv_dH_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:52.056406+00:00
-- url     : https://prove2.me/theorems/21cb0989-1c77-5495-9574-677ed7c0517b
-- title:
--   Clo: fderiv d H apply
-- statement:
--   The Clo construction uses the fderiv d H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L32-L48

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.PlaneEv.Clo.fderiv_dH_apply (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (hf : ContDiff ℝ 2 f)
    (a' b' a x : κ → mixedEmbedding.mixedSpace F) :
    fderiv ℝ (dH a' b' f) x a = fderiv ℝ (fderiv ℝ f) x a a'
      - 2 * Real.pi * Complex.I * ((trL b' a : ℝ) : ℂ) * f x
      - 2 * Real.pi * Complex.I * ((trL b' x : ℝ) : ℂ) * fderiv ℝ f x a := by sorry
