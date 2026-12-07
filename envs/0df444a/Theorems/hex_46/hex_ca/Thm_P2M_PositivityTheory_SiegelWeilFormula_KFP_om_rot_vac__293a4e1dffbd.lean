-- Prove2me | Theorems.hex_46.hex_ca.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_om_rot_vac__293a4e1dffbd
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_om_rot_vac__293a4e1dffbd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:21:56.756472+00:00
-- url     : https://prove2.me/theorems/46cabfa3-b7e1-5441-8936-a05f9cd6eb26
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP om rot vac  293a4e1dffbd: P2 M Positivity Theory Siegel Weil Formula KFP om rot vac  293a4e1dffbd
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP om rot vac  293a4e1dffbd construction uses the P2 M Positivity Theory Siegel Weil Formula KFP om rot vac  293a4e1dffbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L142-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L142-L157

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_56.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LocAddOf
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_61.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_RotVac
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_om_rot_vac__293a4e1dffbd (hT : TAll) (hLO : LocOpEx) (hLI : LocInst) (R : RD d) (t : ℝ) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ g ∈ SB (Yf d), ∀ Ω ∈ d.sch, d.T Ω = vac R g → d.om (rot R t) Ω = χ • Ω := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«om_rot_vac'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_om_rot_vac__293a4e1dffbd
