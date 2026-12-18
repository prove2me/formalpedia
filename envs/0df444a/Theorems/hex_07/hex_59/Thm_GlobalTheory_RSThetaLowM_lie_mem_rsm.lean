-- Prove2me | Theorems.hex_07.hex_59.Thm_GlobalTheory_RSThetaLowM_lie_mem_rsm
-- name    : GlobalTheory.RSThetaLowM.lie_mem_rsm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:56.311509+00:00
-- url     : https://prove2.me/theorems/07594fc7-fbab-5438-87b6-34b5ad204058
-- title:
--   RSTheta Low M: lie mem rsm
-- statement:
--   The RSTheta Low M construction uses the lie mem rsm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNormRsHatLeConst.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNormRsHatLeConst.lean#L29-L33

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
import Definitions.hex_05.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormSmoothSpanNormLeShortRationalVectorStatement
import Definitions.hex_82.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBoundStatement
import Definitions.hex_99.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpanStatement
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MspanLeBddForms
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_1e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InverseTransposeMemCuspFormRapidKernelSpanContraStatement
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology GroundTheory.Automorphic.GJMatrix GlobalTheory.RSThetaLow
open GlobalTheory GlobalTheory.RSThetaLowM
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSThetaLowM.lie_mem_rsm {π : CuspSub E a} (hπ : π.IsUnitary) (X : Lie E a) {F : Sm E a} (hF : F ∈ rsm π) :
    lie E a X F ∈ rsm π := by sorry
