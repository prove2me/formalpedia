-- Prove2me | Theorems.hex_00.hex_b7.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul_out
-- name    : Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_mul_out
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T15:32:14.851983+00:00
-- url     : https://prove2.me/theorems/00b78ed7-07de-4916-a89f-e635f76e8279
-- title:
--   Two By One Block: emb mul out
-- statement:
--   The Two By One Block construction uses the emb mul out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwoByOneBlock.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwoByOneBlock.lean#L190-L195

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoByOneBlock
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_mul_out (M : Mat k r) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (i j : Fin (2 * r + k + 1))
    (hi : ¬ mid k r i) : (embWb k r μ * M) i j = M i j := by sorry
