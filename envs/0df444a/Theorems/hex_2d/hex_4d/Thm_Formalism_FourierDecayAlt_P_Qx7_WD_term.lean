-- Prove2me | Theorems.hex_2d.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_term
-- name    : Formalism.FourierDecayAlt.P.Qx7.WD_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:11.38155+00:00
-- url     : https://prove2.me/theorems/2d4da3e6-45ee-5601-ba04-6ab270c97234
-- title:
--   Qx7: WD term
-- statement:
--   The Qx7 construction uses the WD term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L274-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L274-L300

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)

theorem Formalism.FourierDecayAlt.P.Qx7.WD_term (co : ℂ) (s s' : ℕ) (v : E) {c : Fin r → ℂ} (hc : c l ≠ 0) :
    WD l (fun x : Fin r → ℂ => (co * mu β n s s' (x l)) • v) c
      ((((β + n - s) * co) * mu β n s s' (c l)) • v) ((((β - s') * co) * mu β n s s' (c l)) • v) := by sorry
