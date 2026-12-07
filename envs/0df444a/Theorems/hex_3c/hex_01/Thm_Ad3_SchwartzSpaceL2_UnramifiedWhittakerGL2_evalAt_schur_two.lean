-- Prove2me | Theorems.hex_3c.hex_01.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_evalAt_schur_two
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.evalAt_schur_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:54.81546+00:00
-- url     : https://prove2.me/theorems/3c01795f-a75a-5aee-a50f-7bfcfe38a18d
-- title:
--   Unramified Whittaker GL2: eval At schur two
-- statement:
--   The Unramified Whittaker GL2 construction uses the eval At schur two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SumIccTelescope.lean#L21-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SumIccTelescope.lean#L21-L53

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_35.hex_b9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SumIccTelescope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra Matrix
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.evalAt_schur_two (w : Fin 2 → ℂˣ) (l : Fin 2 → ℤ) (hl : l 1 ≤ l 0) :
    evalAt w (schur l) =
      ∑ j ∈ Finset.Icc (-l 0) (-l 1), ((w 0 : ℂ)) ^ (-j) * ((w 1 : ℂ)) ^ (l 0 + l 1 + j) := by sorry
