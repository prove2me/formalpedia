-- Prove2me | Theorems.hex_1e.hex_16.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_dual
-- name    : GroundTheory.Arith.Abelian.Isogeny.degree_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:49.027221+00:00
-- url     : https://prove2.me/theorems/1e163283-3a04-53db-9315-8732bf4cd759
-- title:
--   Isogeny: degree dual
-- statement:
--   The Isogeny construction uses the degree dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L298-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L298-L301

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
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
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
variable (φ : Isogeny E E')

theorem GroundTheory.Arith.Abelian.Isogeny.degree_dual : φ.dual.degree = φ.degree := by sorry
