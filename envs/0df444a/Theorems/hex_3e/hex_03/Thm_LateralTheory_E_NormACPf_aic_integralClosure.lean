-- Prove2me | Theorems.hex_3e.hex_03.Thm_LateralTheory_E_NormACPf_aic_integralClosure
-- name    : LateralTheory.E.NormACPf.aic_integralClosure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:31.540126+00:00
-- url     : https://prove2.me/theorems/3e037206-7da4-5f7d-9540-b5783efe6e2c
-- title:
--   Norm ACPf: aic integral Closure
-- statement:
--   The Norm ACPf construction uses the aic integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L8-L19

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_a3.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_NormACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.NormACPf

theorem LateralTheory.E.NormACPf.aic_integralClosure (A K : Type) [CommRing A] [CommRing K] [Algebra A K] (hK : AIC K) :
    AIC (integralClosure A K) := by sorry
