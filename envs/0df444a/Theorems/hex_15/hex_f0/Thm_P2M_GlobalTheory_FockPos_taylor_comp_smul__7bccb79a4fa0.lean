-- Prove2me | Theorems.hex_15.hex_f0.Thm_P2M_GlobalTheory_FockPos_taylor_comp_smul__7bccb79a4fa0
-- name    : P2M_GlobalTheory_FockPos_taylor_comp_smul__7bccb79a4fa0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:35:05.116997+00:00
-- url     : https://prove2.me/theorems/15f00253-5a34-507f-afce-cf404d58deda
-- title:
--   P2 M Global Theory Fock Pos taylor comp smul  7bccb79a4fa0: P2 M Global Theory Fock Pos taylor comp smul  7bccb79a4fa0
-- statement:
--   The P2 M Global Theory Fock Pos taylor comp smul  7bccb79a4fa0 construction uses the P2 M Global Theory Fock Pos taylor comp smul  7bccb79a4fa0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetsUnitVacuumEqScaledThetaJets.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetsUnitVacuumEqScaledThetaJets.lean#L24-L31

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntireStatement
import Definitions.hex_fe.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEntireFactorIsThetaFunctionStandardStatement
import Definitions.hex_a5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartZeroNeOfIsVacuumOrientedModelStatement
import Definitions.hex_b8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMonomialAtOriginGaussianEntireOrthonormalStatement
import Definitions.hex_84.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqScaledThetaJets
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockPos

theorem P2M_GlobalTheory_FockPos_taylor_comp_smul__7bccb79a4fa0 (D : D7) {N N' : ℕ} (G : Formalism.MainNotions.TaylorLogMetric.VC D N N' → ℂ) (hG : Differentiable ℂ G) (a : ℂ) (α : Formalism.MainNotions.TaylorLogMetric.Mono D N N') :
    Formalism.MainNotions.TaylorLogMetric.taylor D (fun z => G (a • z)) α = a ^ (α.sum fun _ n => n) * Formalism.MainNotions.TaylorLogMetric.taylor D G α := by sorry

alias «GlobalTheory».«FockPos».«taylor_comp_smul'» := P2M_GlobalTheory_FockPos_taylor_comp_smul__7bccb79a4fa0
