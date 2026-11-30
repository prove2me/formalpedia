-- Prove2me | Theorems.hex_1f.hex_3a.Thm_GroundTheory_Arith_Abelian_endTate_apply
-- name    : GroundTheory.Arith.Abelian.endTate_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:40.854255+00:00
-- url     : https://prove2.me/theorems/1f3aeca2-4aaa-5658-9dc4-c66f7e82a1c4
-- title:
--   Abelian: end Tate apply
-- statement:
--   The Abelian construction uses the end Tate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L93-L96

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem GroundTheory.Arith.Abelian.endTate_apply (a : isogEnd E) (t : TateModule ℓ E.toAffine.Point) (k : ℕ) :
    ((endTate ℓ a t : TateModule ℓ E.toAffine.Point) : ℕ → E.toAffine.Point) k =
      homPt a ((t : ℕ → E.toAffine.Point) k) := by sorry
