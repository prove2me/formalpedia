-- Prove2me | Theorems.hex_2b.hex_71.Thm_GlobalTheory_TypeSum_CoefClos_umat_emb
-- name    : GlobalTheory.TypeSum.CoefClos.umat_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:59.551409+00:00
-- url     : https://prove2.me/theorems/2b71ce82-068b-5d41-84e6-172cbb8214b6
-- title:
--   Coef Clos: umat emb
-- statement:
--   The Coef Clos construction uses the umat emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RightDerivativeRelationOfLocallyUniformLimit.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RightDerivativeRelationOfLocallyUniformLimit.lean#L50-L50

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeRelationOfLocallyUniformLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefClos
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CoefClos.umat_emb (ε : Fin n → Bool) : Topology.IsClosedEmbedding (fun g : UJ ε => umat g) := by sorry
