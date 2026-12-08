-- Prove2me | Theorems.hex_36.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_derEnd_mem_leftInv_bfbbb8591db2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_derEnd_mem_leftInv_bfbbb8591db2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:43:27.408572+00:00
-- url     : https://prove2.me/theorems/36e5bf1c-751e-5bc2-8b55-70dce15283a7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block der End mem left Inv bfbbb8591db2: P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block der End mem left Inv bfbb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block der End mem left Inv bfbbb8591db2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block der End mem left Inv bfbbb8591db2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerEndMemLeftInv.lean#L300-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerEndMemLeftInv.lean#L300-L304

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreservedStatement
import Definitions.hex_8b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GelfandEigenvalueCasimirScalarStatement
import Definitions.hex_96.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlockStatement
import Definitions.hex_15.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
import Definitions.hex_fe.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisBlockEntriesStatement
import Definitions.hex_ab.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntriesStatement
import Definitions.hex_9d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntriesStatement
import Definitions.hex_88.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtensionStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
import Theorems.hex_0a.hex_11.Thm_GlobalTheory_Eis_EisCoeffAt_leftInv
import Theorems.hex_35.hex_72.Thm_GlobalTheory_Eis_EisValueAt_leftInv
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_UAut_IsConstTermOn_leftInv
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_derEnd_mem_leftInv_bfbbb8591db2 (hθ : IsInfFam θ) (U : Subgroup (GA D V)) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (F : GlobalTheory.Mem.AutSpace.SmFun θ V) (hF : F ∈ leftInv θ U) : GlobalTheory.Mem.RealTranslate.derEnd hθ τ Z F ∈ leftInv θ U := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«MonicBlock».«derEnd_mem_leftInv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_derEnd_mem_leftInv_bfbbb8591db2
