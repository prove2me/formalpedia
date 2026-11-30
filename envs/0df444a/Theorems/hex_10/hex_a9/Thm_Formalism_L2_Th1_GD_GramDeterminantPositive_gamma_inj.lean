-- Prove2me | Theorems.hex_10.hex_a9.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_gamma_inj
-- name    : Formalism.L2.Th1.GD.GramDeterminantPositive.gamma_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:37.378672+00:00
-- url     : https://prove2.me/theorems/10a97e5e-572b-5567-8862-f9101e6a41f1
-- title:
--   Gram Determinant Positive: gamma inj
-- statement:
--   The Gram Determinant Positive construction uses the gamma inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L82-L94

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

theorem Formalism.L2.Th1.GD.GramDeterminantPositive.gamma_inj {K : Type} [Field K] (ι : ℂ ≃+* K) {Wt : Type} [Fintype Wt] [DecidableEq Wt]
    (g : (Wt → ℂ) ≃ₗ[ℂ] (Wt → ℂ)) (u : Wt → K)
    (h : ∀ w', ∑ w, ι (g.symm (Pi.single w 1) w') * u w = 0) (w : Wt) : u w = 0 := by sorry
