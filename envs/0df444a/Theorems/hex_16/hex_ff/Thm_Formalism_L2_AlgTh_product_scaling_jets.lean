-- Prove2me | Theorems.hex_16.hex_ff.Thm_Formalism_L2_AlgTh_product_scaling_jets
-- name    : Formalism.L2.AlgTh.product_scaling_jets
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:11.458965+00:00
-- url     : https://prove2.me/theorems/16ffbbb2-5f86-5b3e-85bf-94c201139d88
-- title:
--   Alg Th: product scaling jets
-- statement:
--   The Alg Th construction uses the product scaling jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/JetsInOfOneVariable.lean#L42-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/JetsInOfOneVariable.lean#L42-L90

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_3d.hex_39.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_JetsInOfOneVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.G (linSub JetsIn JetsIn1)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
open Formalism.InvariantFactorPaths.G7 (at1)
open LinearSubstitutionJets

theorem Formalism.L2.AlgTh.product_scaling_jets : ProdScaleJets := by sorry
