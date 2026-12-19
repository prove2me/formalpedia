-- Prove2me | Theorems.hex_0d.hex_a3.Thm_P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94
-- name    : P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:32:06.162906+00:00
-- url     : https://prove2.me/theorems/0da3d550-e3d9-5a62-b58a-db1d74f1069b
-- title:
--   P2 M Crystalline Semistable Comparison Glue P  b cup 17fbe9bd4c94: P2 M Crystalline Semistable Comparison Glue P  b cup 17fbe9bd4c94
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue P  b cup 17fbe9bd4c94 construction uses the P2 M Crystalline Semistable Comparison Glue P  b cup 17fbe9bd4c94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L37-L42

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueP'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94 (hC : B.Compat l) (M : Model l K) {i j : ℕ} (x : (M.HA true).N i) (y : (M.HA true).N j)
    (z : (M.HA true).N (i + j)) (hz : (M.HA true).cup x y z) :
    M.MA.cup ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true i).lim x) ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true j).lim y)
      ((GlueB'.βS hC (B.schFn M.p) (okToOC l K) true (i + j)).lim z) := by sorry

alias «CrystallineSemistableComparison».«GlueP'».«b_cup» := P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94
