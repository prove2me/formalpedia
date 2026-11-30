-- Prove2me | Theorems.hex_33.hex_65.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_normSq_sum
-- name    : Formalism.FourierDecayAlt.P.MeanNormSquaredBound.normSq_sum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:25:35.452989+00:00
-- url     : https://prove2.me/theorems/3365dcf1-2a31-4c61-85fd-4e29e04ea81f
-- title:
--   Mean Norm Squared Bound: norm Sq sum
-- statement:
--   The Mean Norm Squared Bound construction uses the norm Sq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanNormSquaredBound.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeanNormSquaredBound.lean#L27-L32

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_03.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanNormSquaredBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.MeanNormSquaredBound
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.MeanNormSquaredBound.normSq_sum {ι : Type} (S : Finset ι) (c : ι → ℂ) (v : ι → E) :
    ((‖∑ i ∈ S, c i • v i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * inner ℂ (v j) (v i) := by sorry
