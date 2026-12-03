-- Prove2me | Theorems.hex_1c.hex_d2.Thm_GroundTheory_Global_fieldRange_le_powField_of_not_isSeparable
-- name    : GroundTheory.Global.fieldRange_le_powField_of_not_isSeparable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T00:59:46.571477+00:00
-- url     : https://prove2.me/theorems/1cd2d632-ea29-5113-9876-2ea1f3ac29db
-- title:
--   Global: field Range le pow Field of not is Separable
-- statement:
--   The Global construction uses the field Range le pow Field of not is Separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L29-L34

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]

theorem GroundTheory.Global.fieldRange_le_powField_of_not_isSeparable (φ : Isogeny E E') (hφ : ¬ φ.IsSeparable) :
    φ.comap.fieldRange ≤ powField E p := by sorry
