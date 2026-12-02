-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_leaf_weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:33:01.387973+00:00
-- url     : https://prove2.me/submissions/2418b0d2-58bf-44c0-a274-9dd645a24953

import Theorems.hex_1b.hex_c4.Thm_QEC_Distillation_hActualRawTree_leaf_raw_positive
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

/- Adapted from QudeLeap/Lean-QECert (Apache-2.0), commit 4a64933303628b4f94c4567347e86636853f64a4, QEC/Distillation/MagicStateThreshold/Universality.lean. Changes: platform dependency imports, fresh private helper names, and top-level solution name. -/


theorem solution
    (h : DensityOperator QubitSpace) (target : ZMod 8) (blocks : Nat)
    (rho : DensityOperator QubitSpace) (leaf : BK05RawLeaf)
    (hmem : leaf ∈ hActualRawTree h target blocks rho) :
    0 ≤ rawWeight leaf := by
  change 0 ≤ (LinearMap.trace Complex QubitSpace leaf.raw).re
  exact (Complex.nonneg_iff.mp
    (hActualRawTree_leaf_raw_positive h target blocks rho leaf hmem).trace_nonneg).1
