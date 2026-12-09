-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmoothRep.Rep.isOpen_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:55.809682+00:00
-- url     : https://prove2.me/submissions/58e84d8a-4222-454e-8b93-76937ee88091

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
import Theorems.hex_6c.hex_d2.Thm_GlobalTheory_CompanionTheory_SmoothRep_Rep_cv_fin
import Theorems.hex_b7.hex_94.Thm_GlobalTheory_CuspRep_isOpen_stab_of_mem_nhds
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_d5.hex_ec.Thm_GlobalTheory_SuVPar_one_mem
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_b6.hex_2d.Thm_UpperTheory_Reformulated_B_IsOpenStabilizer_isOpen_stab_of_mem_nhds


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
variable (μ)
namespace GlobalTheory.CompanionTheory.SmoothRep.Rep
theorem _root_.solution (hUo : IsOpen (U : Set (GL (Fin a) (Af E)))) (hUc : IsCompact (U : Set (GL (Fin a) (Af E))))
    {β : Lie E a → ℂ} (hβ : IsTest β) {Fl : GA E a → ℂ} (hFl : LocallyIntegrable Fl μ) :
    IsOpen {k | finRep E a k ⟨_, cv_mem_Sm μ hUo hUc hβ hFl⟩ = ⟨_, cv_mem_Sm μ hUo hUc hβ hFl⟩} :=
  isOpen_stab_of_mem_nhds _ _ (Filter.mem_of_superset (hUo.mem_nhds U.one_mem) fun u hu =>
    Subtype.ext (funext fun x => cv_fin μ U β Fl hu x))
end GlobalTheory.CompanionTheory.SmoothRep.Rep
