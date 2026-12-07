-- Prove2me | Theorems.hex_10.hex_99.Thm_Ad3_GA_Gr_conv
-- name    : Ad3.GA.Gr.conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:31.953058+00:00
-- url     : https://prove2.me/theorems/10994528-ad40-5b58-84d8-b20332a14f28
-- title:
--   Gr: conv
-- statement:
--   The Gr construction uses the conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthAd.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthAd.lean#L21-L32

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_39.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
import Mathlib
import Definitions.hex_7c.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open Ad3 Ad3.GA Ad3.GA.Gr

theorem Ad3.GA.Gr.conv {X d β0 β1 β2 na nb nab H c : ℝ} (hβ1 : 0 < β1) (hβ2 : 0 < β2)
    (ha : na * β1 = β0) (hb : nb * β2 = β1) (hab : nab * β2 = β0)
    (h1 : X * β2 ≤ c ^ 5 * H ^ 6 * β1) (h2 : d * β1 ≤ c ^ 7 * H ^ 6 * X ^ 2 * β0)
    (h3 : d * β2 ≤ c ^ 3 * H ^ 2 * X * β0) :
    X ≤ c ^ 5 * H ^ 6 * nb ∧ d ≤ c ^ 7 * H ^ 6 * X ^ 2 * na ∧ d ≤ c ^ 3 * H ^ 2 * X * nab := by sorry
