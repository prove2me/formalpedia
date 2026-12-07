-- Prove2me | Theorems.hex_08.hex_70.Thm_Ad3_GA_CtvP_survU_out
-- name    : Ad3.GA.CtvP.survU_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:18.15302+00:00
-- url     : https://prove2.me/theorems/08703c2d-daef-5514-aae6-7dbe3f76e0d2
-- title:
--   Ctv P: surv U out
-- statement:
--   The Ctv P construction uses the surv U out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L361-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L361-L375

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
variable {ξ : Fin 2 → ℚ} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)

theorem Ad3.GA.CtvP.survU_out :
    (Quotient.mk _ (gU hξ0 hξ1) : NQ).out.val 1 1 = 0 ∧
      (Quotient.mk _ (gU hξ0 hξ1) : NQ).out.val 1 0 = ξ 1 ∧
      (Quotient.mk _ (gU hξ0 hξ1) : NQ).out.val 0 1 = ξ 0 * ξ 1 := by sorry
