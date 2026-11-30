-- Prove2me | Theorems.hex_17.hex_a0.Thm_GlobalTheory_WigSh_norm_adjoint_real_pow_smul
-- name    : GlobalTheory.WigSh.norm_adjoint_real_pow_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:23:05.211163+00:00
-- url     : https://prove2.me/theorems/17a074b1-2d2a-5c0c-af2d-d13ca764c691
-- title:
--   Wig Sh: norm adjoint real pow smul
-- statement:
--   The Wig Sh construction uses the norm adjoint real pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointApplyOfNormPreserving.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormAdjointApplyOfNormPreserving.lean#L37-L44

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_3a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
import Definitions.hex_a3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointApplyOfNormPreserving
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

theorem GlobalTheory.WigSh.norm_adjoint_real_pow_smul {V U : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (A : U →L[ℂ] V) (t : ℝ) (d : ℕ) (v : V) :
    ‖ContinuousLinearMap.adjoint (((t : ℂ) ^ d) • A) v‖ ^ 2 =
      (t ^ 2) ^ d * ‖ContinuousLinearMap.adjoint A v‖ ^ 2 := by sorry
