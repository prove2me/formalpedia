-- Prove2me | Theorems.hex_42.hex_99.Thm_GlobalTheory_RSUnfoldW_ratMirU_zero
-- name    : GlobalTheory.RSUnfoldW.ratMirU_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:11:08.661348+00:00
-- url     : https://prove2.me/theorems/42999ae1-f2d4-5233-b3ae-ba6f40262158
-- title:
--   RSUnfold W: rat Mir U zero
-- statement:
--   The RSUnfold W construction uses the rat Mir U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralRankinSelbergThetaEqWhittakerUnfolding.lean#L199-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralRankinSelbergThetaEqWhittakerUnfolding.lean#L199-L203

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolicStatement
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolicStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicCharStatement
import Definitions.hex_54.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittakerStatement
import Definitions.hex_f6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZeroStatement
import Definitions.hex_aa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralRankinSelbergThetaEqWhittakerUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors NNReal
noncomputable section
open GlobalTheory GlobalTheory.RSUnfoldW
open GlobalTheory.CuspGeneric GlobalTheory.MirTower GlobalTheory.ThetaPoisson GroundTheory.Global
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSUnfoldW.ratMirU_zero (E : Type) [Field E] [NumberField E] (a : ℕ) : ratMirU E a 0 = GlobalTheory.CellDec.NE E a := by sorry
