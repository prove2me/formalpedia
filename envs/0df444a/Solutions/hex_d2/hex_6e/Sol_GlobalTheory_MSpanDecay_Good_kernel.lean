-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.Good.kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:55:05.600245+00:00
-- url     : https://prove2.me/submissions/7c97287f-6501-417d-b56e-47643b932c87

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
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_MSpanDecay_kSpan_le_Sm
import Theorems.hex_96.hex_5b.Thm_GlobalTheory_MSpanDecay_kSpan_decays_growth
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_MSpanDecay_word_mem_kSpan
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace GlobalTheory.MSpanDecay
namespace Good
theorem _root_.solution {G : GA E a → ℂ} (hG : Good G) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → ℂ} {γ : X → GL (Fin a) (Cinf E)} (hk : GlobalTheory.JSW.IsRapidInf ν k γ) :
    Good (fun g : GA E a => ∫ x, k x * G (g * infGL E a (γ x)) ∂ν) := by
  have hm : (fun g : GA E a => ∫ x, k x * G (g * infGL E a (γ x)) ∂ν) ∈ kSpan E a :=
    Submodule.subset_span ⟨X, inferInstance, ν, inferInstance, k, γ, G, hk, hG, rfl⟩
  exact ⟨kSpan_le_Sm hm, fun l => kSpan_decays_growth _ (word_mem_kSpan l _ hm)⟩
end Good
end GlobalTheory.MSpanDecay
