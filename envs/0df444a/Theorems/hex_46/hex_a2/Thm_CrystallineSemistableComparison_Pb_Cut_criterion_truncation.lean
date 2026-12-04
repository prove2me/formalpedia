-- Prove2me | Theorems.hex_46.hex_a2.Thm_CrystallineSemistableComparison_Pb_Cut_criterion_truncation
-- name    : CrystallineSemistableComparison.Pb.Cut.criterion_truncation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:22.233148+00:00
-- url     : https://prove2.me/theorems/46a28ed9-d17d-57f7-9f3d-1c0c6a499ebd
-- title:
--   Cut: criterion truncation
-- statement:
--   The Cut construction uses the criterion truncation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/CriterionTruncation.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/CriterionTruncation.lean#L66-L67

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
open CrystallineSemistableComparison.Pb.Cut
variable (E : Frame Φ (d + 1))
variable {E} (Q : Poly Φ)

theorem CrystallineSemistableComparison.Pb.Cut.criterion_truncation {a : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Crit a r) : (Q1 Q).Crit (fun r => (a r).res (U E)) r := by sorry
