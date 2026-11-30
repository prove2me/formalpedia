-- Prove2me | Theorems.hex_38.hex_1b.Thm_GlobalTheory_OscGauss_continuous_matrix_inv_of_isUnit_det
-- name    : GlobalTheory.OscGauss.continuous_matrix_inv_of_isUnit_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:07:37.037379+00:00
-- url     : https://prove2.me/theorems/381b1b34-c479-5bab-96f1-cbe4a16ccd20
-- title:
--   Osc Gauss: continuous matrix inv of is Unit det
-- statement:
--   The Osc Gauss construction uses the continuous matrix inv of is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOscillatorGaussianKernelRight.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOscillatorGaussianKernelRight.lean#L11-L14

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_99.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOscillatorGaussianKernelRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss

theorem GlobalTheory.OscGauss.continuous_matrix_inv_of_isUnit_det {T n : Type} [TopologicalSpace T] [Fintype n] [DecidableEq n]
    {M : T → Matrix n n ℂ} (hM : Continuous M) (h : ∀ t, IsUnit (M t).det) : Continuous fun t => (M t)⁻¹ := by sorry
