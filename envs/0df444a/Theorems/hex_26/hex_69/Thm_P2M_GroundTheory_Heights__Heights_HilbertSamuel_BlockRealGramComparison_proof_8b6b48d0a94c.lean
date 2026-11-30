-- Prove2me | Theorems.hex_26.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_proof_8b6b48d0a94c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_proof_8b6b48d0a94c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:02.946378+00:00
-- url     : https://prove2.me/theorems/2669dd91-c744-5730-b8dd-56086568f71e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison proof 8b6b48d0a94c: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison proof 8b6b48d0a94c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison proof 8b6b48d0a94c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison proof 8b6b48d0a94c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L296-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L296-L325

import Mathlib
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_d9.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionSup
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockRealGramComparison
import Theorems.hex_a3.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MinkowskiCount_proof_01169b87d790
import Theorems.hex_a9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_proof_b3ca7df9965c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_proof_8b6b48d0a94c (hR : BlockResolutionSupBound.Statement) (hS : SupBoundBlock.Statement)
    (hN : SupBoundCount.Statement) : BlockRealGramComparison.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockRealGramComparison».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_proof_8b6b48d0a94c
