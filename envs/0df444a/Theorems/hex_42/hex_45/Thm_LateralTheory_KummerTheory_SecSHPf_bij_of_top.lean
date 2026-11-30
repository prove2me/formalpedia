-- Prove2me | Theorems.hex_42.hex_45.Thm_LateralTheory_KummerTheory_SecSHPf_bij_of_top
-- name    : LateralTheory.KummerTheory.SecSHPf.bij_of_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:56.39249+00:00
-- url     : https://prove2.me/theorems/4245bc55-38e0-4f36-809a-dba3469ecc96
-- title:
--   Sec SHPf: bij of top
-- statement:
--   The Sec SHPf construction uses the bij of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SecSHPf.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SecSHPf.lean#L8-L22

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SecSHPf

theorem LateralTheory.KummerTheory.SecSHPf.bij_of_top (R : Type) [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0})
    (hU : ∀ S ∈ Scheme.etaleTopology U, S (𝟙 U)) : Function.Bijective (ofRings.sec M U) := by sorry
