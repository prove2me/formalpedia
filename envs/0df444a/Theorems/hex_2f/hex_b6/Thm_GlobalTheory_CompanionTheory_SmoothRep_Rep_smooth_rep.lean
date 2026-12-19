-- Prove2me | Theorems.hex_2f.hex_b6.Thm_GlobalTheory_CompanionTheory_SmoothRep_Rep_smooth_rep
-- name    : GlobalTheory.CompanionTheory.SmoothRep.Rep.smooth_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:31:20.625071+00:00
-- url     : https://prove2.me/theorems/2fb6fbe9-3827-5963-9e87-aefc216f1934
-- title:
--   Rep: smooth rep
-- statement:
--   The Rep construction uses the smooth rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteL2SmoothRepresentative.lean#L230-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteL2SmoothRepresentative.lean#L230-L298

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_03.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterEnvelopingCommutesLieStatement
import Definitions.hex_fc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslationLieConjugateStatement
import Definitions.hex_46.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExponentialPathExistsStatement
import Definitions.hex_9d.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionContinuousCompactSupportStatement
import Definitions.hex_13.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionDerivativeIsTestStatement
import Definitions.hex_d4.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesOneParameterFlowStatement
import Definitions.hex_3e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionRightInvariantOpenCompactStatement
import Definitions.hex_d1.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionMaximalCompactEquivariantStatement
import Definitions.hex_df.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionSplitCentreInvariantStatement
import Definitions.hex_c1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteIrreducibleFixedVectorsStatement
import Definitions.hex_04.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionSmoothLieDerivativeStatement
import Definitions.hex_99.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTestFunctionFixedSubspaceStatement
import Definitions.hex_58.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteL2SmoothRepresentative
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep GlobalTheory.CompanionTheory.SmoothRep.Rep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable {μ}
variable {U : Subgroup (GL (Fin a) (Af E))}

theorem GlobalTheory.CompanionTheory.SmoothRep.Rep.smooth_rep (H : Submodule ℂ (L2 (latticeGL E a) μ)) (hH : H ≤ L2cusp μ)
    (hI : IsIrredSubrep (R (latticeGL E a) μ) H) (F : L2 (latticeGL E a) μ) (hFH : F ∈ H) (hF : IsKFinL2 μ F) :
    ∃ φ : Sm E a, lift (latticeGL E a) F =ᵐ[μ] φ.1 ∧ MemL2Quotient (latticeGL E a) μ φ.1 ∧ (∀ γ g, φ.1 (ratGL E a γ * g) = φ.1 g) ∧
      (∀ t g, φ.1 (splitCentre E a t * g) = φ.1 g) ∧ IsOpen {k | finRep E a k φ = φ} ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)) ∧
      FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) '' Zalg E a)) := by sorry
