-- Prove2me | Theorems.hex_24.hex_46.Thm_GroundTheory_Global_invConst_map
-- name    : GroundTheory.Global.invConst_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:57:31.759054+00:00
-- url     : https://prove2.me/theorems/2446e548-ab13-5403-aa90-b57fe4c5ed4f
-- title:
--   Global: inv Const map
-- statement:
--   The Global construction uses the inv Const map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L87-L90

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F'] (σ : F →+* F') {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
omit [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F] [DecidableEq F']

theorem GroundTheory.Global.invConst_map (φ : Isogeny E E') : invConst (φ.map σ) = σ (invConst φ) := by sorry
