-- Prove2me | Theorems.hex_0e.hex_a8.Thm_GlobalTheory_WeilL2Words_adelic_schwartz_slice_l2_word_bound
-- name    : GlobalTheory.WeilL2Words.adelic_schwartz_slice_l2_word_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:48.037641+00:00
-- url     : https://prove2.me/theorems/0ea8edbf-2425-5394-bb53-385b12f0b637
-- title:
--   Weil L2 Words: adelic schwartz slice l2 word bound
-- statement:
--   The Weil L2 Words construction uses the adelic schwartz slice l2 word bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzL2WordBoundExists.lean#L25-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzL2WordBoundExists.lean#L25-L102

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_fe.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerDerivativeSliceDirectionalAddPhaseStatement
import Definitions.hex_de.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedSpaceDualVectorTraceFormStatement
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivApplyEqFoldrDirectionalFderivStatement
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMultilinearMapNormLeSumBasisValuesStatement
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPowLeConstMulOneAddSumAbsBasisCoordPowStatement
import Definitions.hex_e1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceMultiplicationDerivativeWordIteratedFDerivStatement
import Definitions.hex_a4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwiseStatement
import Definitions.hex_ad.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzL2WordBoundExists
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open scoped Classical
open GlobalTheory GlobalTheory.WeilL2Words

theorem GlobalTheory.WeilL2Words.adelic_schwartz_slice_l2_word_bound : ∀ (F : Type) [Field F] [NumberField F] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ]
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), GlobalTheory.WeilL2Words.IsStdInf F ψ → ∀ i j : ℕ,
    ∃ (L : List (List ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)))) (C : ℝ), ∀ Φ ∈ GlobalTheory.WeilM.schA F κ, ∀ y : (κ → FiniteAdeleRing (𝓞 F) F),
      ENNReal.ofReal (∫ x, (‖x‖ ^ i * ‖iteratedFDeriv ℝ j (fun x => Φ (GlobalTheory.WeilCont.adeleJoin F x y)) x‖) ^ 2) ≤
        ENNReal.ofReal C * (L.map fun w => ∫⁻ x, ‖GlobalTheory.WeilL2Words.word F ψ w Φ (GlobalTheory.WeilCont.adeleJoin F x y)‖ₑ ^ 2).sum := by sorry
