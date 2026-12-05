-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.HermB.theta_contra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:56.400481+00:00
-- url     : https://prove2.me/submissions/abd681a0-248f-4253-aeee-98f44cbd64a8

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_44.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ProductTransposeInverseDualReverseImports
import Mathlib
import Definitions.hex_b0.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GelfandKazhdanContragredientImports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_fe.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ParabolicInductionFiniteLength
import Definitions.hex_b8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFree
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_69.hex_c6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ThetaContra
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_CompanionTheory_LSocle_comp_thetaW_thetaW
import Theorems.hex_a9.hex_7c.Thm_GlobalTheory_CompanionTheory_LSocle_equiv_contra_comp_thetaW
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil Zc Zc.Cos
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open CompanionTheory.RgGu.NR.HermB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR.HermB
theorem _root_.solution (hGK : GKLocal k) {N : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GL (Fin N) k) W) (hs : IsSmooth π) (hi : π.IsIrreducible) :
    Nonempty (Representation.Equiv (π.comp (thetaW k N)) (contra π)) := by
  have E := GlobalTheory.CompanionTheory.LSocle.equiv_contra_comp_thetaW hGK (π.comp (thetaW k N))
    (by rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π]; exact hs) (by rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π]; exact hi)
  rwa [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π] at E
end CompanionTheory.RgGu.NR.HermB
