-- Prove2me | Theorems.hex_23.hex_89.Thm_GlobalTheory_MSpanDecay_norm_le_of_short_vector_mspanR
-- name    : GlobalTheory.MSpanDecay.norm_le_of_short_vector_mspanR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:36.810839+00:00
-- url     : https://prove2.me/theorems/2389446a-62bf-5854-bbbd-1dea4225bdd3
-- title:
--   MSpan Decay: norm le of short vector mspan R
-- statement:
--   The MSpan Decay construction uses the norm le of short vector mspan R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormSmoothSpanNormLeShortRationalVector.lean#L130-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormSmoothSpanNormLeShortRationalVector.lean#L130-L141

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodSmoothDecayModerateGrowthRightTranslateStatement
import Definitions.hex_1f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeSmoothOfChartDifferentiableLieDerivStableStatement
import Definitions.hex_7f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysAtShortRationalVectorsRapidKernelOperatorStatement
import Definitions.hex_24.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModerateGrowthRapidKernelOperatorStatement
import Definitions.hex_4c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealChartRapidKernelOperatorStatement
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidKernelIntegralConjLieDerivativeMemSpanStatement
import Definitions.hex_f3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormSmoothSpanNormLeShortRationalVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.MSpanDecay.norm_le_of_short_vector_mspanR : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (π : CuspSub E a), π.IsUnitary → ∀ φ : Sm E a, (φ ∈ π.V ∨ φ.1 ∈ GlobalTheory.JSW.mspanR π) → ∀ l : List (Lie E a),
    ∀ L : Set (Fin a → Af E), IsCompact L → ∀ C₀ : Set (GA E a), IsCompact C₀ → ∀ N : ℕ, ∃ C : ℝ,
      ∀ g : GA E a, ∀ c ∈ C₀, ∀ ξ : Fin a → E, ξ ≠ 0 →
        (fun i => pFin E (((fun j => algebraMap E (Ad E) (ξ j)) ᵥ* g.val) i)) ∈ L →
          ‖(GlobalTheory.GLFin.word l φ).1 (g * c)‖ ≤
            C * (‖fun i => pInf E (((fun j => algebraMap E (Ad E) (ξ j)) ᵥ* g.val) i)‖ ^ (a * Module.finrank ℚ E) /
              (ideleModule E (GeneralLinearGroup.det g) : ℝ)) ^ N := by sorry
