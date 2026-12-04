-- Prove2me | Theorems.hex_34.hex_b9.Thm_GlobalTheory_LetterLen_map_proj
-- name    : GlobalTheory.LetterLen.map_proj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:29:44.11829+00:00
-- url     : https://prove2.me/theorems/34b9970c-6382-5f66-9a10-96ee738aca32
-- title:
--   Letter Len: map proj
-- statement:
--   The Letter Len construction uses the map proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LetterSquaredLengthLeFlowHeight.lean#L74-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LetterSquaredLengthLeFlowHeight.lean#L74-L120

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SplitBaseChange
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_21.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LetterSquaredLengthLeFlowHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LetterLen
open Classical

theorem GlobalTheory.LetterLen.map_proj {E : Type} [Field E] [NumberField E] {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (L : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (S : Set (Fin g → ℂ)) (hS : Submodule.span ℝ S = ⊤)
    (h : ∀ (a : 𝓞 E), ∀ v ∈ S, L (fun j => ty j (a : E) * v j) = fun j => ty j (a : E) * L v j) (ρ : E →+* ℂ)
    (v : Fin g → ℂ) : L (fun j => if ty j = ρ then v j else 0) = fun j => if ty j = ρ then L v j else 0 := by sorry
