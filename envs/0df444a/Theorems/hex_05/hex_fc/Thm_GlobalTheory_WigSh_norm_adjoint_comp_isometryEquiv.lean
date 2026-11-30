-- Prove2me | Theorems.hex_05.hex_fc.Thm_GlobalTheory_WigSh_norm_adjoint_comp_isometryEquiv
-- name    : GlobalTheory.WigSh.norm_adjoint_comp_isometryEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:23:35.53813+00:00
-- url     : https://prove2.me/theorems/05fc2871-80e8-5cab-9775-bfbdf34e7698
-- title:
--   Wig Sh: norm adjoint comp isometry Equiv
-- statement:
--   The Wig Sh construction uses the norm adjoint comp isometry Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointCompIsometryEquiv.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointCompIsometryEquiv.lean#L15-L21

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_11.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBoundStatement
import Definitions.hex_1d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfIsTypeOfParamEq
import Definitions.hex_7e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapComp
import Definitions.hex_c9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapZeroOfContraction
import Definitions.hex_da.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointCompIsometryEquiv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory GlobalTheory.WigSh

theorem GlobalTheory.WigSh.norm_adjoint_comp_isometryEquiv {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [CompleteSpace V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    [NormedAddCommGroup V₃] [InnerProductSpace ℂ V₃] [CompleteSpace V₃]
    (A : V₂ →L[ℂ] V₁) (φ : V₃ ≃ₗᵢ[ℂ] V₂) (v : V₁) :
    ‖ContinuousLinearMap.adjoint (A.comp (φ : V₃ →L[ℂ] V₂)) v‖ = ‖ContinuousLinearMap.adjoint A v‖ := by sorry
