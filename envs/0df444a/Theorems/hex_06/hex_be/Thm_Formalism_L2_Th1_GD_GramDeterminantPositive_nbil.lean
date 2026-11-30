-- Prove2me | Theorems.hex_06.hex_be.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nbil
-- name    : Formalism.L2.Th1.GD.GramDeterminantPositive.nbil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:39.001157+00:00
-- url     : https://prove2.me/theorems/06be28f0-919a-5b80-b8cd-5103f7ba9cf3
-- title:
--   Gram Determinant Positive: nbil
-- statement:
--   The Gram Determinant Positive construction uses the nbil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L46-L48

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem Formalism.L2.Th1.GD.GramDeterminantPositive.nbil {J : Type} [Fintype J] {q : J → J → K} {X Y : J → K} (hq : ∀ j k, ‖q j k‖ ≤ 1) (hX : ∀ j, ‖X j‖ ≤ 1)
    (hY : ∀ j, ‖Y j‖ ≤ 1) : ‖∑ j, ∑ k, X j * q j k * Y k‖ ≤ 1 := by sorry
