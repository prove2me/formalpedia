-- Prove2me | Theorems.hex_36.hex_74.Thm_GroundTheory_Global_dualOver_comp
-- name    : GroundTheory.Global.dualOver_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:58:28.5242+00:00
-- url     : https://prove2.me/theorems/3674c9f8-2c15-5acb-af7a-e7a0873b4fc7
-- title:
--   Global: dual Over comp
-- statement:
--   The Global construction uses the dual Over comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DualDescent.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DualDescent.lean#L58-L63

import Mathlib
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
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
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]

theorem GroundTheory.Global.dualOver_comp (φ : Isogeny E E') :
    (dualOver φ).comp φ = mulIsogeny E φ.degree (isogeny_degree_ne_zero φ) := by sorry
