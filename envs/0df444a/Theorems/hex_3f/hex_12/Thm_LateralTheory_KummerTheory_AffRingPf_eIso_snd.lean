-- Prove2me | Theorems.hex_3f.hex_12.Thm_LateralTheory_KummerTheory_AffRingPf_eIso_snd
-- name    : LateralTheory.KummerTheory.AffRingPf.eIso_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:04.05592+00:00
-- url     : https://prove2.me/theorems/3f12e387-b803-5a0f-b3f5-b3140c44434f
-- title:
--   Aff Ring Pf: e Iso snd
-- statement:
--   The Aff Ring Pf construction uses the e Iso snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AffRingPf.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AffRingPf.lean#L30-L32

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_61.hex_1b.Def_Development_EtaleCohomology_KummerTheory_AffRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AffRingPf
variable {X : Scheme.{0}} [IsAffine X] {R : CommRingCat.{0}} (p : X ⟶ Spec R)

theorem LateralTheory.KummerTheory.AffRingPf.eIso_snd (A : Under R) : (eIso p A).hom ≫ pullback.snd _ _ =
    Spec.map (pushout.inl A.hom (phi p)) := by sorry
