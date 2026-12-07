-- Prove2me | Theorems.hex_43.hex_a1.Thm_GlobalTheory_CompanionTheory_PrimalInt_bound_of_det_ne
-- name    : GlobalTheory.CompanionTheory.PrimalInt.bound_of_det_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:01.826065+00:00
-- url     : https://prove2.me/theorems/43a1d3ec-03cb-5244-84ef-9edf7baf48e4
-- title:
--   Primal Int: bound of det ne
-- statement:
--   The Primal Int construction uses the bound of det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegralBoundOfParts.lean#L145-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegralBoundOfParts.lean#L145-L178

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C Ad3.LR.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalInt

theorem GlobalTheory.CompanionTheory.PrimalInt.bound_of_det_ne (N : ℕ) (C K σ I E A c2 c1 nh : ℝ) (hA : 0 < A) (hc : 0 ≤ c2)
    (hnh : 0 ≤ nh) (hc1 : 1 ≤ c1) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hI : I ≤ K * A⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N)) (hI0 : 0 ≤ I)
    (hcE : c1 ≤ 2 * (1 + E)) :
    I * A ^ (-(1 : ℝ) / 2) * (C * A⁻¹ ^ (1 / 2 - σ) * (c2 / A ^ 2) ^ ((2 * σ - 1) / 2)) ≤
      (|C| * K * 2 ^ N) * (A ^ (-1 - σ) * c2 ^ ((2 * σ - 1) / 2) / ((1 + nh) ^ N * c1 ^ N)) := by sorry
