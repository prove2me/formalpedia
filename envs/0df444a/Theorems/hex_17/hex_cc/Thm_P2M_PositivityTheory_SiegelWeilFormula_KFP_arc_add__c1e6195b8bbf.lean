-- Prove2me | Theorems.hex_17.hex_cc.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_add__c1e6195b8bbf
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_add__c1e6195b8bbf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:01:14.553915+00:00
-- url     : https://prove2.me/theorems/17ccd823-e7ae-57ad-9bea-d4f198413d59
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP arc add  c1e6195b8bbf: P2 M Positivity Theory Siegel Weil Formula KFP arc add  c1e6195b8bbf
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP arc add  c1e6195b8bbf construction uses the P2 M Positivity Theory Siegel Weil Formula KFP arc add  c1e6195b8bbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L43-L48

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_0e.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinRealAdSmul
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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_add__c1e6195b8bbf (R : RD d) (X Y : Mx F E d.m d.n) : arc R (X + Y) = arc R X + arc R Y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«arc_add'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_add__c1e6195b8bbf
