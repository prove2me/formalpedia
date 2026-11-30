-- Prove2me | Theorems.hex_2e.hex_2a.Thm_LateralTheory_E_NormACPf_aic_spec_field
-- name    : LateralTheory.E.NormACPf.aic_spec_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:02:13.646067+00:00
-- url     : https://prove2.me/theorems/2e2a5e0a-3726-555d-9a50-fee930faa073
-- title:
--   Norm ACPf: aic spec field
-- statement:
--   The Norm ACPf construction uses the aic spec field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L33-L45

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

theorem LateralTheory.E.NormACPf.aic_spec_field (K : Type) [Field K] (hA : AIC K) (W : (Spec (CommRingCat.of K)).Opens) :
    AIC Γ(Spec (CommRingCat.of K), W) := by sorry
