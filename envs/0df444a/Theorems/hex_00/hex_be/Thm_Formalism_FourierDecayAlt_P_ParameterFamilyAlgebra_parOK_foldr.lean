-- Prove2me | Theorems.hex_00.hex_be.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_foldr
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_foldr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:37:18.001029+00:00
-- url     : https://prove2.me/theorems/00be5e6c-2fa6-542e-bca7-21c3efaec598
-- title:
--   Parameter Family Algebra: par OK foldr
-- statement:
--   The Parameter Family Algebra construction uses the par OK foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGConst.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGConst.lean#L141-L146

import Definitions.hex_70.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParFamIntegrable
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_ff.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_foldr (L : List ((Q.Mx k ρ → E) → Q.Mx k ρ → E)) (hL : ∀ T ∈ L, ParOK k ρ T) :
    ParOK k ρ (fun f => L.foldr (fun T h => T h) f) := by sorry
