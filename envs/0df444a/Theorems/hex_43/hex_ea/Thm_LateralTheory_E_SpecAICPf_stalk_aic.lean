-- Prove2me | Theorems.hex_43.hex_ea.Thm_LateralTheory_E_SpecAICPf_stalk_aic
-- name    : LateralTheory.E.SpecAICPf.stalk_aic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:35.126214+00:00
-- url     : https://prove2.me/theorems/43ea3ea7-e3d4-58df-a575-f20e67423bd3
-- title:
--   Spec AICPf: stalk aic
-- statement:
--   The Spec AICPf construction uses the stalk aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L116-L120

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_32.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_SpecAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SpecAICPf
open CategoryTheory AlgebraicGeometry

theorem LateralTheory.E.SpecAICPf.stalk_aic (B : CommRingCat.{0}) (hA : AIC B) (x : Spec B) : AIC ((Spec B).presheaf.stalk x) := by sorry
