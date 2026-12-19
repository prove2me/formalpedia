-- Prove2me | Theorems.hex_3f.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_finite_slices_glPart_c35bef4d4dce
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_finite_slices_glPart_c35bef4d4dce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:34:50.716414+00:00
-- url     : https://prove2.me/theorems/3f594fbe-3f0f-5007-8076-9bd627d3d558
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg finite slices gl Part c35bef4d4dce: P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg finite slices gl Part c35b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg finite slices gl Part c35bef4d4dce construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg finite slices gl Part c35bef4d4dce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L192-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L192-L322

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_ec.hex_c9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_bc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactBlockLeviSecond
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormBlockEmbLeftInvariant
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfIsBlockEmb
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KinfFinite
import Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
import Definitions.hex_75.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_IsCuspidalCompBlockEmb
import Definitions.hex_a6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecInv
import Definitions.hex_a7.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_EnvRepAllInjective
import Definitions.hex_f7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaxCompactRealPointsOfOrthonormalFramesStatement
import Definitions.hex_8b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieOneParameterIsRealOneParamSubgroupAdelStatement
import Definitions.hex_a5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameFamilyCompactRepresentation
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_49.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonicStatement
import Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsBlockPointStatement
import Definitions.hex_8b.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLiftStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_85.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesGlPart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.CoreGL GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.CoreGL.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.CuspRep

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_finite_slices_glPart_c35bef4d4dce : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ → ∀ (V : HSp D) (U : Subgroup (GA D V)), IsOpen (U : Set (GA D V)) → ∀ (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsFrameFam V ε fr → ∀ (W : D.what₂.Tau → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)] [∀ τ, FiniteDimensional ℂ (W τ)] (ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)), (∀ τ, IsContRep (ρ τ)) → ∀ (c : D.what₂.Tau → ℕ → ℂ) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E), GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ T : Finset (Fin m), T.Nonempty → ∀ k ∈ T, ∀ b : GA D V, FiniteDimensional ℂ (Submodule.span ℂ (sliceSet (cuspOn θ V X Y T U ε fr ρ c) (glPart D.sp.cm.sig V.gram X Y T k) (levi D.sp.cm.sig V.gram X Y T) b)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«CoreGL».«Rg».«finite_slices_glPart» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_finite_slices_glPart_c35bef4d4dce
