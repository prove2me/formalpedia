-- Prove2me | Theorems.hex_0e.hex_19.Thm_CrystallineSemistableComparison_PAlg_PdOk_acr_toAcr
-- name    : CrystallineSemistableComparison.PAlg.PdOk.acr_toAcr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:48.631271+00:00
-- url     : https://prove2.me/theorems/0e197d3b-1771-5ff1-afe4-437d49784394
-- title:
--   Pd Ok: acr to Acr
-- statement:
--   The Pd Ok construction uses the acr to Acr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L229-L231

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
variable {A B C}

theorem CrystallineSemistableComparison.PAlg.PdOk.acr_toAcr {f : A.A →+* B.A} (h : PdOk f) (n : ℕ) (x : A.W) :
    h.acr n (A.toAcr n x) = B.toAcr n (WittVector.map f x) := by sorry
