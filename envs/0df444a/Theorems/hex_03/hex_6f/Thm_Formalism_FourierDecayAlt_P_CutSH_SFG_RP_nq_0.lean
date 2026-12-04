-- Prove2me | Theorems.hex_03.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_nq_0
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.RP.nq_0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:27.715746+00:00
-- url     : https://prove2.me/theorems/036fc9b4-9931-5b8f-a25d-3b0cb8909844
-- title:
--   RP: nq 0
-- statement:
--   The RP construction uses the nq 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L37-L44

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.RP.nq_0 (y : U.RC k 1 ρ) (Q : B.Mat k (1 + ρ)) (q : Fin (2 * (1 + ρ) + k + 1)) :
    (U.Rn k 1 ρ y * Q) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) q =
      Q (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) q +
        ∑ v, -Matrix.vecMul (star (cy y)) (Hpk k ρ) v * Q (U.eB k 1 ρ (Sum.inl (Sum.inr v))) q +
        (-(1 / 2 : ℂ) * nn y + Complex.I * (dy y : ℂ)) * Q (U.eB k 1 ρ (Sum.inr 0)) q := by sorry
