-- Prove2me | Theorems.hex_41.hex_a1.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
-- name    : P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:33:32.838184+00:00
-- url     : https://prove2.me/theorems/41a15997-1bf9-5280-8807-5ad7bfa1fd28
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  cup ex 18760caccdef: P2 M Crystalline Semistable Comparison Glue L  cup ex 18760caccdef
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  cup ex 18760caccdef construction uses the P2 M Crystalline Semistable Comparison Glue L  cup ex 18760caccdef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L60-L63

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_56.hex_30.Thm_CrystallineSemistableComparison_GlueLim_cup_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueL'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (Amp : ∀ M : Model l K, E.LineData M.X → Prop)

theorem P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef (hC : B.CompatH l) {M : Model l K} (a : (dat Amp).Ch M) {i j : ℕ} (x : ((dat Amp).H a).N i)
    (y : ((dat Amp).H a).N j) : ∃ z, ((dat Amp).H a).cup x y z := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«cup_ex» := P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
