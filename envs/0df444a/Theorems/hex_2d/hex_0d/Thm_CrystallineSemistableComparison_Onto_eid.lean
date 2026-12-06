-- Prove2me | Theorems.hex_2d.hex_0d.Thm_CrystallineSemistableComparison_Onto_eid
-- name    : CrystallineSemistableComparison.Onto.eid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:25.48591+00:00
-- url     : https://prove2.me/theorems/2d0d4c7e-32ac-5f31-b0c1-6ddddb44c93a
-- title:
--   Onto: eid
-- statement:
--   The Onto construction uses the eid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/RhsF.lean#L18-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/RhsF.lean#L18-L71

import Definitions.hex_03.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_CastTRfl
import Definitions.hex_9a.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_T2a
import Definitions.hex_3f.hex_73.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_GenPb
import Definitions.hex_a2.hex_16.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_RhsF
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Onto.eid (hC : CupLaws) (hS : Slant) (P : HTPre l K) {M : Model l K} (hM : M.Sm) {d : ℕ} (Dt : Dat hC P M d)
    {a' n : ℕ} (x : Hdg M.q a' n) {α : ℕ} (φ' : Module.Dual K (Hdg M.q α (2 + 2 * d))) :
    lhsF hC P Dt x φ' = rhsF hC P Dt x φ' := by sorry
