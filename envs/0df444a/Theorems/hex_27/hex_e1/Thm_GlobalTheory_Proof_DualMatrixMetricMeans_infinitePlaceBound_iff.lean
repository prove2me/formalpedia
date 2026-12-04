-- Prove2me | Theorems.hex_27.hex_e1.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_infinitePlaceBound_iff
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.infinitePlaceBound_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:49:17.509251+00:00
-- url     : https://prove2.me/theorems/27e1e414-14b1-582e-8b06-16c44fb7e3c1
-- title:
--   Dual Matrix Metric Means: infinite Place Bound iff
-- statement:
--   The Dual Matrix Metric Means construction uses the infinite Place Bound iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L174-L190

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem GlobalTheory.Proof.DualMatrixMetricMeans.infinitePlaceBound_iff [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (O : FunData K Df)
    {XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ}
    {vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K)} (h : LinTie O XM vm) (C b : ℝ) :
    LeafIP S.toIndefData O C b ↔
      (Df.U Bs.μ0 ≤ LinearMap.ker vm → MeanNormBound Df XM vm C O.f O.m O.N b (Real.log b) (O.Sig0 C b)) ∧
        -(3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * Real.log b) ≤ meanInf K (lamMin hW S) := by sorry
