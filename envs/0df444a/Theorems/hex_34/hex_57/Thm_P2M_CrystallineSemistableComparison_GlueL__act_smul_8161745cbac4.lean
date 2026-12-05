-- Prove2me | Theorems.hex_34.hex_57.Thm_P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4
-- name    : P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:42:25.418748+00:00
-- url     : https://prove2.me/theorems/3457095b-c8a8-53cd-97b8-192914209b2a
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  act smul 8161745cbac4: P2 M Crystalline Semistable Comparison Glue L  act smul 8161745cbac4
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  act smul 8161745cbac4 construction uses the P2 M Crystalline Semistable Comparison Glue L  act smul 8161745cbac4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L26-L28

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_44.hex_d0.Thm_CrystallineSemistableComparison_GlueLim_act_smul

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

theorem P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4 {M : Model l K} (a : (dat Amp).Ch M) (j : ℕ) (σ : K.fixingSubgroup) (c : (per l K).A)
    (y : ((dat Amp).A a).N j) : ((dat Amp).A a).act j σ (c • y) = (per l K).σA σ c • ((dat Amp).A a).act j σ y := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«act_smul» := P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4
