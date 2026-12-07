-- Prove2me | Theorems.hex_03.hex_8c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_gau_eq__087b184d858c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_gau_eq__087b184d858c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:01:33.919628+00:00
-- url     : https://prove2.me/theorems/038c709b-1851-5119-8d92-705723fd1914
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP gau eq  087b184d858c: P2 M Positivity Theory Siegel Weil Formula KFP gau eq  087b184d858c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP gau eq  087b184d858c construction uses the P2 M Positivity Theory Siegel Weil Formula KFP gau eq  087b184d858c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L84-L96

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_0e.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinRealAdSmul
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_gau_eq__087b184d858c (R : RD d) (X : Mx F E d.m d.n) : gau R X = (Real.exp (-(2 * Real.pi * ‖arc R X‖ ^ 2)) : ℂ) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«gau_eq'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_gau_eq__087b184d858c
