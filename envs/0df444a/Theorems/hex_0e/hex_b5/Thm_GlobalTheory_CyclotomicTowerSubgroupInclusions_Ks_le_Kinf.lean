-- Prove2me | Theorems.hex_0e.hex_b5.Thm_GlobalTheory_CyclotomicTowerSubgroupInclusions_Ks_le_Kinf
-- name    : GlobalTheory.CyclotomicTowerSubgroupInclusions.Ks_le_Kinf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T15:31:55.140114+00:00
-- url     : https://prove2.me/theorems/0eb5cb97-cb42-423a-ad9b-792b40fd38cf
-- title:
--   Cyclotomic Tower Subgroup Inclusions: Ks le Kinf
-- statement:
--   The Cyclotomic Tower Subgroup Inclusions construction uses the Ks le Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateInvariantsCyclotomicTwist.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateInvariantsCyclotomicTwist.lean#L19-L20

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_bd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicPropertiesStatement
import Definitions.hex_fc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValIntStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegersStatement
import Definitions.hex_59.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerGeneratorMatrixPerturbationStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_4c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwist
import Theorems.hex_a3.hex_6f.Thm_GlobalTheory_Cyc_AlmostTrace_Ks_le_Kinf
import Theorems.hex_4a.hex_17.Thm_GlobalTheory_TateDecomp_Ks_le_Kinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.CyclotomicTowerSubgroupInclusions
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CyclotomicTowerSubgroupInclusions.Ks_le_Kinf (K : FinExt l) (j : ℕ) : Ks K j ≤ Kinf K := by sorry
