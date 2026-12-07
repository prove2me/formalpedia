-- Prove2me | Theorems.hex_36.hex_ae.Thm_GlobalTheory_NormalCore_exists_pos_sum
-- name    : GlobalTheory.NormalCore.exists_pos_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:16:34.647301+00:00
-- url     : https://prove2.me/theorems/36ae2b22-c48e-5032-8a0e-3dcf4f1cc502
-- title:
--   Normal Core: exists pos sum
-- statement:
--   The Normal Core construction uses the exists pos sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearNontrivialCharacter.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearNontrivialCharacter.lean#L35-L39

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_43.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScalingStatement
import Definitions.hex_ba.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartitionStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueSecondClopenPartitionStatement
import Definitions.hex_e1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCoverStatement
import Definitions.hex_da.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopenStatement
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransformStatement
import Definitions.hex_31.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariantStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnitStatement
import Definitions.hex_f4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGlStatement
import Definitions.hex_f8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExistsStatement
import Definitions.hex_5f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExistsStatement
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransformStatement
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearNontrivialCharacter
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.exists_pos_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℂ) (c : ℂ)
    (hf : ∀ i ∈ s, ∃ r : ℝ, 0 < r ∧ f i = r * c) : ∃ P : ℝ, 0 < P ∧ ∑ i ∈ s, f i = P * c := by sorry
