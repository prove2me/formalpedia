-- Prove2me | Theorems.hex_41.hex_b5.Thm_P2M_Ad3_GA_CtvP_ctY__term_e45b3e068cd2
-- name    : P2M_Ad3_GA_CtvP_ctY__term_e45b3e068cd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:55.760597+00:00
-- url     : https://prove2.me/theorems/41b5e17a-8818-5e6f-9afe-48be9b49d6af
-- title:
--   P2 M Ad3 GA Ctv P ct Y  term e45b3e068cd2: P2 M Ad3 GA Ctv P ct Y  term e45b3e068cd2
-- statement:
--   The P2 M Ad3 GA Ctv P ct Y  term e45b3e068cd2 construction uses the P2 M Ad3 GA Ctv P ct Y  term e45b3e068cd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L137-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L137-L158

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

theorem P2M_Ad3_GA_CtvP_ctY__term_e45b3e068cd2 {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) (hC : ContW) {W : G3 → ℂ} (hW : W ∈ V)
    (g : G3) (γ : GL (Fin 2) ℚ) :
    ∫ y in vecDomain ℚ (Fin 2), W (dia (e2 γ * sw) * (lowM (y 0) * uni 0 0 (y 1) * g))
      ∂vecMeasure ℚ (Fin 2) = 0 := by sorry

alias «Ad3».«GA».«CtvP».«ctY'_term» := P2M_Ad3_GA_CtvP_ctY__term_e45b3e068cd2
