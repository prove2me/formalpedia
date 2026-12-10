-- Prove2me | Theorems.hex_3d.hex_c6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_isContRep_repOf_146c04d3589c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_isContRep_repOf_146c04d3589c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:35:36.614682+00:00
-- url     : https://prove2.me/theorems/3dc65da4-94dc-5440-9190-469d121decc0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg is Cont Rep rep Of 146c04d3589c: P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg is Cont Rep rep Of 146c04d358
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg is Cont Rep rep Of 146c04d3589c construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg is Cont Rep rep Of 146c04d3589c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L90-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L90-L117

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
variable {G K : Type} [Group G] [Group K]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_isContRep_repOf_146c04d3589c [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K] (S : Submodule ℂ (K → ℂ))
    [FiniteDimensional ℂ S] (hS : ∀ f ∈ S, ∀ k, (fun x => f (x * k)) ∈ S) (hc : ∀ f ∈ S, Continuous f) (α : G →* K)
    (hα : Continuous α) : IsContRep (repOf S hS α) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«CoreGL».«Rg».«isContRep_repOf» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_isContRep_repOf_146c04d3589c
