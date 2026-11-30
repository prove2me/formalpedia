-- Prove2me | Theorems.hex_23.hex_23.Thm_LateralTheory_EtaleTrace_LRingPf_unit_pull
-- name    : LateralTheory.EtaleTrace.LRingPf.unit_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:05.664193+00:00
-- url     : https://prove2.me/theorems/23234131-ea1c-57f1-9963-a425db807109
-- title:
--   LRing Pf: unit pull
-- statement:
--   The LRing Pf construction uses the unit pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L211-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L211-L212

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

theorem LateralTheory.EtaleTrace.LRingPf.unit_pull {Y X : Scheme.{0}} (f : Y ⟶ X) (hl : IsUnit (l : Γ(X, ⊤))) : IsUnit (l : Γ(Y, ⊤)) := by sorry
