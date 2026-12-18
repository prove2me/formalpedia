-- Prove2me | Theorems.hex_0c.hex_c2.Thm_GlobalTheory_RSPole_rs_pole_conj
-- name    : GlobalTheory.RSPole.rs_pole_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:37:43.88686+00:00
-- url     : https://prove2.me/theorems/0cc2ef4c-ed5d-5ac4-b223-2c34a730d79e
-- title:
--   RSPole: rs pole conj
-- statement:
--   The RSPole construction uses the rs pole conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLPoleAtOneConj.lean#L52-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLPoleAtOneConj.lean#L52-L100

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_05.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralPoleRapidKernelSpanStatement
import Definitions.hex_f7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedThetaIntegralEqMulSchurEulerProductStatement
import Definitions.hex_34.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProducStatement
import Definitions.hex_af.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableCompInfGLProd
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MspanLeBddForms
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConj
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup
  Formalism.L2.Host GlobalTheory.JSW
open scoped ENNReal nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.RSPole

theorem GlobalTheory.RSPole.rs_pole_conj : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CG E a), 1 ≤ a → π.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T π → ∃ L : ℝ → ℝ, (∀ x : ℝ, 1 < x → HasProd (fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} => locL (Ideal.absNorm w.1.asIdeal) (sat π w.1) ((sat π w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ)) (L x : ℂ) ∧ 1 ≤ L x) ∧ ContinuousOn L (Set.Ioi 1) ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (fun x => (x - 1) * L x) (𝓝[>] 1) (𝓝 c) := by sorry
