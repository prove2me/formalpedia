-- Prove2me | Theorems.hex_03.hex_b7.Thm_GroundTheory_Arith_Abelian_Isogeny_ofMap_y
-- name    : GroundTheory.Arith.Abelian.Isogeny.ofMap_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:28.835681+00:00
-- url     : https://prove2.me/theorems/03b7e4ab-f9cb-4a6c-8f19-d0ef2e883a90
-- title:
--   Isogeny: of Map y
-- statement:
--   The Isogeny construction uses the of Map y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L251-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L251-L253

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Arith.Abelian.Isogeny.ofMap_y (ψ : Isogeny (E.map σ) (E'.map σ))
    (x y : E.toAffine.FunctionField) (hx : ffMap σ E x = ψ.x) (hy : ffMap σ E y = ψ.y) :
    (Isogeny.ofMap σ ψ x y hx hy).y = y := by sorry
