-- Prove2me | Theorems.hex_40.hex_2c.Thm_GlobalTheory_CompanionTheory_StdChart_keep_of_low
-- name    : GlobalTheory.CompanionTheory.StdChart.keep_of_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:46:43.978799+00:00
-- url     : https://prove2.me/theorems/402c16d7-8a3a-5a1c-8c57-a3ae95f47584
-- title:
--   Std Chart: keep of low
-- statement:
--   The Std Chart construction uses the keep of low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L184-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L184-L194

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)

theorem GlobalTheory.CompanionTheory.StdChart.keep_of_low {M : Matrix (Fin (n + n)) (Fin (n + n)) (AE D)}
    (h : ∀ i j : Fin n, M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0) {x : Fin (n + n) → AE D}
    (hx : x ∈ GlobalTheory.StdUnn.upperHalf D n) : M *ᵥ x ∈ GlobalTheory.StdUnn.upperHalf D n := by sorry
