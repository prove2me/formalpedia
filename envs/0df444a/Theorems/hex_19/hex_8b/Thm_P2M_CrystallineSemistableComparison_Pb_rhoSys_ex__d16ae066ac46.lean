-- Prove2me | Theorems.hex_19.hex_8b.Thm_P2M_CrystallineSemistableComparison_Pb_rhoSys_ex__d16ae066ac46
-- name    : P2M_CrystallineSemistableComparison_Pb_rhoSys_ex__d16ae066ac46
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:50:48.73995+00:00
-- url     : https://prove2.me/theorems/198b5d4d-27f1-5e09-8ec4-c1ec3761afc0
-- title:
--   P2 M Crystalline Semistable Comparison Pb rho Sys ex  d16ae066ac46: P2 M Crystalline Semistable Comparison Pb rho Sys ex  d16ae066ac46
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb rho Sys ex  d16ae066ac46 construction uses the P2 M Crystalline Semistable Comparison Pb rho Sys ex  d16ae066ac46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/CrystallineDeRhamFirstChernExists.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/CrystallineDeRhamFirstChernExists.lean#L26-L27

import Mathlib
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_da.hex_a4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LieComplementChartContDiffAt
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_0d.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineDeRhamFirstChernExists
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
open Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_Pb_rhoSys_ex__d16ae066ac46 [FiniteDimensional ℚ_[l] K] (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK) :
    Nonempty (RhoSys S Model.Sm (dat Amp) fun {M} a c => IsFirstChernDeRham M.q (lineK a.1) c) := by sorry

alias «CrystallineSemistableComparison».«Pb».«rhoSys_ex'» := P2M_CrystallineSemistableComparison_Pb_rhoSys_ex__d16ae066ac46
