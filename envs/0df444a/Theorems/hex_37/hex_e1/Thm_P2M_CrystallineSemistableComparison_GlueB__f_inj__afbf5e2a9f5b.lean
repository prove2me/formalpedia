-- Prove2me | Theorems.hex_37.hex_e1.Thm_P2M_CrystallineSemistableComparison_GlueB__f_inj__afbf5e2a9f5b
-- name    : P2M_CrystallineSemistableComparison_GlueB__f_inj__afbf5e2a9f5b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:43:27.816638+00:00
-- url     : https://prove2.me/theorems/37e128f2-a505-5543-8128-e83c127db76e
-- title:
--   P2 M Crystalline Semistable Comparison Glue B  f inj  afbf5e2a9f5b: P2 M Crystalline Semistable Comparison Glue B  f inj  afbf5e2a9f5b
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue B  f inj  afbf5e2a9f5b construction uses the P2 M Crystalline Semistable Comparison Glue B  f inj  afbf5e2a9f5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/AtlasOf.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/AtlasOf.lean#L51-L57

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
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
open CategoryTheory Limits AlgebraicGeometry
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueB'
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (Amp : ∀ M : Model l K, E.LineData M.X → Prop)

theorem P2M_CrystallineSemistableComparison_GlueB__f_inj__afbf5e2a9f5b (hMain : B.Main l) (hC : B.Compat l) {M : Model l K} (a : (dat Amp).Ch M) (hM : M.Sm) (j : ℕ) :
    ∃ n : ℕ, ∀ x, bβ' Amp hC a j x = 0 → (per l K).t ^ n • x = 0 := by sorry

alias «CrystallineSemistableComparison».«GlueB'».«f_inj'» := P2M_CrystallineSemistableComparison_GlueB__f_inj__afbf5e2a9f5b
