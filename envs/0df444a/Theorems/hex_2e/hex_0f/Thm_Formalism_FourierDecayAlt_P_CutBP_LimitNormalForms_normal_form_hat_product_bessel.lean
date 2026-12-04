-- Prove2me | Theorems.hex_2e.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_normal_form_hat_product_bessel
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.normal_form_hat_product_bessel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:17:37.344668+00:00
-- url     : https://prove2.me/theorems/2e0fd4a2-bd6f-5a0d-aa52-d44eef36f045
-- title:
--   Limit Normal Forms: normal form hat product bessel
-- statement:
--   The Limit Normal Forms construction uses the normal form hat product bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/NFHatProdKBS.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/NFHatProdKBS.lean#L11-L14

import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
import Definitions.hex_2c.hex_c2.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatKBSOf
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_10.hex_6b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFHatProdKBS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.normal_form_hat_product_bessel : NFHatProdKBS := by sorry
