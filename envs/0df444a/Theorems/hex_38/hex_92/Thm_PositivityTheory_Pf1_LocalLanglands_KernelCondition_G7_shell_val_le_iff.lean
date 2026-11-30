-- Prove2me | Theorems.hex_38.hex_92.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_shell_val_le_iff
-- name    : PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.shell_val_le_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:26.371756+00:00
-- url     : https://prove2.me/theorems/3892d96b-e6d4-5a81-96f5-7136d96ee13f
-- title:
--   G7: shell val le iff
-- statement:
--   The G7 construction uses the shell val le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ContinuousOfIsSmoothChar.lean#L113-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ContinuousOfIsSmoothChar.lean#L113-L131

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.KernelCondition PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.shell_val_le_iff {n : ℤ} {a : ℕ} (ha : 1 ≤ a) (y : kˣ)
    (t : unitsModFiltration k a) :
    valuation k ((y : k) - (shellPt (n - a) t : k)) ≤ valuation k ((unifUnit k ^ n : kˣ) : k) ↔
      unifUnit k ^ (-(n - a)) * y ∈ unitsModCoset t := by sorry
