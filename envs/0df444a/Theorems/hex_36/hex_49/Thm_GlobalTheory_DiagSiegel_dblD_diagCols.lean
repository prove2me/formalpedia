-- Prove2me | Theorems.hex_36.hex_49.Thm_GlobalTheory_DiagSiegel_dblD_diagCols
-- name    : GlobalTheory.DiagSiegel.dblD_diagCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:46:49.488747+00:00
-- url     : https://prove2.me/theorems/364905a8-fc99-5db5-b7fb-be2ce9f11469
-- title:
--   Diag Siegel: dbl D diag Cols
-- statement:
--   The Diag Siegel construction uses the dbl D diag Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelRuleDiagonalDoubledSchroedingerModel.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelRuleDiagonalDoubledSchroedingerModel.lean#L25-L34

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ad.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHeisenbergInvariantFormEqSmulDiagonalIntStatement
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalThetaIntegralEqNonzeroMulDiagonalStatement
import Definitions.hex_c1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalThetaIntegralSiegelRuleDoubledWeilStatement
import Definitions.hex_55.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleDiagonalDoubledSchroedingerModel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DiagSiegel
open MeasureTheory

theorem GlobalTheory.DiagSiegel.dblD_diagCols {R E : Type} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : R)] (c : E →ₐ[R] E)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ξ : E} {JA : Matrix α α E}
    {JB : Matrix β β E} {κ : Type} [Fintype κ] (d : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp c ξ JA JB) κ)
    (z : Matrix α β E) :
    (GlobalTheory.DblSchr.dblD c d).e (z * (GlobalTheory.WeilM.diagCols β : Matrix (β ⊕ β) β E)ᵀ) =
      (Sum.elim (d.e z).1 (d.e z).1, Sum.elim (d.e z).2 (-(d.e z).2)) := by sorry
