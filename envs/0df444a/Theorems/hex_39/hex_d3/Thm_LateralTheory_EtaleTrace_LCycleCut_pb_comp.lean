-- Prove2me | Theorems.hex_39.hex_d3.Thm_LateralTheory_EtaleTrace_LCycleCut_pb_comp
-- name    : LateralTheory.EtaleTrace.LCycleCut.pb_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:48.937373+00:00
-- url     : https://prove2.me/theorems/39d34f5d-538b-5183-9d9a-962cebc1db18
-- title:
--   LCycle Cut: pb comp
-- statement:
--   The LCycle Cut construction uses the pb comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCycleCut.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCycleCut.lean#L116-L118

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_06.hex_00.Def_Development_EtaleCohomology_EtaleTrace_LCycleCut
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LCycleCut

theorem LateralTheory.EtaleTrace.LCycleCut.pb_comp (l : ℕ) [Fact l.Prime] {Z Y X : Scheme.{0}} (g : Z ⟶ Y) (f : Y ⟶ X) (n : ℤ) (x : V l X n) :
    pb l g n (pb l f n x) = pb l (g ≫ f) n x := by sorry
