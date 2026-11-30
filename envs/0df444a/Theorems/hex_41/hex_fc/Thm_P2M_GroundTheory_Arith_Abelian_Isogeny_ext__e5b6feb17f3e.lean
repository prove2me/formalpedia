-- Prove2me | Theorems.hex_41.hex_fc.Thm_P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e
-- name    : P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:08.100413+00:00
-- url     : https://prove2.me/theorems/41fc99f0-0cd7-5b23-8691-cf2e6c840f01
-- title:
--   P2 M Ground Theory Arith Abelian Isogeny ext  e5b6feb17f3e: P2 M Ground Theory Arith Abelian Isogeny ext  e5b6feb17f3e
-- statement:
--   The P2 M Ground Theory Arith Abelian Isogeny ext  e5b6feb17f3e construction uses the P2 M Ground Theory Arith Abelian Isogeny ext  e5b6feb17f3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L167-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L167-L167

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e {φ ψ : Isogeny E E'} (h : φ.1 = ψ.1) : φ = ψ := by sorry

alias «GroundTheory».«Arith».«Abelian».«Isogeny».«ext'» := P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e
