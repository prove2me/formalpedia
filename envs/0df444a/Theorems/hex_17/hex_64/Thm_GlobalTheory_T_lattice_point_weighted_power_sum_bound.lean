-- Prove2me | Theorems.hex_17.hex_64.Thm_GlobalTheory_T_lattice_point_weighted_power_sum_bound
-- name    : GlobalTheory.T.lattice_point_weighted_power_sum_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:12.261197+00:00
-- url     : https://prove2.me/theorems/176487af-761d-575f-9887-f9d2b18d7b58
-- title:
--   T: lattice point weighted power sum bound
-- statement:
--   The T construction uses the lattice point weighted power sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePointWeightedPowerSumBoundStatement.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePointWeightedPowerSumBoundStatement.lean#L16-L22

import Mathlib
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointWeightedPowerSumBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_70.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointWeightedPowerSumBoundStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_point_weighted_power_sum_bound : ∀ (ι : Type) [Fintype ι] (s : ℝ), 1 < s → ∃ C : ℝ, ∀ (S : Type) (f : S → ι → ℝ) (K : ℝ) (A : ι → ℝ),
    (∀ c w, 0 ≤ f c w) → 0 ≤ K → (∀ w, 0 < A w) →
    (∀ T : ι → ℝ, (∀ w, 0 ≤ T w) → {c | ∀ w, f c w ≤ T w}.Finite ∧
      ({c | ∀ w, f c w ≤ T w}.ncard : ℝ) ≤ 1 + K * ∏ w, T w) →
    ∑' c : S, ENNReal.ofReal ((∏ w, (A w + f c w)) ^ (-s)) ≤
      ENNReal.ofReal (C * (1 + K * ∏ w, A w) * (∏ w, A w) ^ (-s)) := by sorry
