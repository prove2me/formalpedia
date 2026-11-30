-- Prove2me | Theorems.hex_43.hex_8e.Thm_LateralTheory_EtaleTrace_LRingPf_pb_tmul
-- name    : LateralTheory.EtaleTrace.LRingPf.pb_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:19.508781+00:00
-- url     : https://prove2.me/theorems/438e21f3-6f12-4bf3-b2f8-c65769d5c71e
-- title:
--   LRing Pf: pb tmul
-- statement:
--   The LRing Pf construction uses the pb tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L199-L201

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable (l : ℕ) [Fact l.Prime]

theorem LateralTheory.EtaleTrace.LRingPf.pb_tmul {Y X : Scheme.{0}} (f : Y ⟶ X) (n : ℤ) (x : Hl l (sch.obj X) n 0) :
    pb l f n ((1 : ℚ_[l]) ⊗ₜ x) = (1 : ℚ_[l]) ⊗ₜ pullHl l (sch.map f) n 0 x := by sorry
