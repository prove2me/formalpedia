-- Prove2me | Theorems.hex_22.hex_2b.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_sum_inj
-- name    : Formalism.FourierDecayAlt.P.FiniteSumLocalExpansion.sum_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T17:44:04.959644+00:00
-- url     : https://prove2.me/theorems/222bc65b-ad49-41a0-a08c-9bb0a298c17c
-- title:
--   Finite Sum Local Expansion: sum inj
-- statement:
--   The Finite Sum Local Expansion construction uses the sum inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FiniteSumLocalExpansion.lean#L273-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FiniteSumLocalExpansion.lean#L273-L298

import Definitions.hex_6d.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourTermExpansion
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_15.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfCVUnderIntOfParts
import Definitions.hex_44.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOrbitSet
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FiniteSumLocalExpansion
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B5 Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal
  Formalism.FourierDecayAlt.P.FourTermExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.FiniteSumLocalExpansion.sum_inj {t n : ℕ} {M : Type*} [AddCommMonoid M] (e : Fin t ≃ Fin n) (F : (Fin t → Fin n) → M)
    (hF : ∀ c, ¬ Function.Injective c → F c = 0) :
    ∑ c, F c = ∑ τ : Equiv.Perm (Fin t), F (e ∘ τ) := by sorry
