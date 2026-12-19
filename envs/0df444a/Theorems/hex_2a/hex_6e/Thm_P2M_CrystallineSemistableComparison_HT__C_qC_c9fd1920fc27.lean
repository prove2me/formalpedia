-- Prove2me | Theorems.hex_2a.hex_6e.Thm_P2M_CrystallineSemistableComparison_HT__C_qC_c9fd1920fc27
-- name    : P2M_CrystallineSemistableComparison_HT__C_qC_c9fd1920fc27
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:28:47.999627+00:00
-- url     : https://prove2.me/theorems/2a6e78bd-a133-527c-9cac-9729ae2b357a
-- title:
--   P2 M Crystalline Semistable Comparison HT  C q C c9fd1920fc27: P2 M Crystalline Semistable Comparison HT  C q C c9fd1920fc27
-- statement:
--   The P2 M Crystalline Semistable Comparison HT  C q C c9fd1920fc27 construction uses the P2 M Crystalline Semistable Comparison HT  C q C c9fd1920fc27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/SmoothQ.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/SmoothQ.lean#L31-L32

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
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
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_HT__C_qC_c9fd1920fc27 (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (q : ℚ_[l]) : period_ring_base.σC g (qC l q) = qC l q := by sorry

alias «CrystallineSemistableComparison».«HT».«σC_qC» := P2M_CrystallineSemistableComparison_HT__C_qC_c9fd1920fc27
