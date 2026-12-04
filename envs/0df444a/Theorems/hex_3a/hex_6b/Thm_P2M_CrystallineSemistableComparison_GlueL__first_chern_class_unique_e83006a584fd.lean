-- Prove2me | Theorems.hex_3a.hex_6b.Thm_P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
-- name    : P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:36:56.504808+00:00
-- url     : https://prove2.me/theorems/3a6bbacb-32ba-50c1-acf0-3089708001e3
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  first chern class unique e83006a584fd: P2 M Crystalline Semistable Comparison Glue L  first chern class unique e83006a584fd
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  first chern class unique e83006a584fd construction uses the P2 M Crystalline Semistable Comparison Glue L  first chern class unique e83006a584fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L51-L53

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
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

theorem P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd (hR : E.RIn l) (hU : E.FirstChernUniqueEtale) (hEt : ∀ M D, Amp M D → Etale D.f) {M : Model l K} (a : (dat Amp).Ch M)
    (x y : ((dat Amp).A a).N 2) : (dat Amp).c1A a x → (dat Amp).c1A a y → x = y := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«first_chern_class_unique» := P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
