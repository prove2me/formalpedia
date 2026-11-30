-- Prove2me | Theorems.hex_29.hex_47.Thm_GlobalTheory_CompanionTheory_PresSobA_LimSmooth_tendstoLocallyUniformlyOn_frame
-- name    : GlobalTheory.CompanionTheory.PresSobA.LimSmooth.tendstoLocallyUniformlyOn_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:27.836029+00:00
-- url     : https://prove2.me/theorems/29478072-4560-56a0-a964-081edb657475
-- title:
--   Lim Smooth: tendsto Locally Uniformly On frame
-- statement:
--   The Lim Smooth construction uses the tendsto Locally Uniformly On frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformLimitRightDerivatives.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformLimitRightDerivatives.lean#L15-L55

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansionStatement
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
import Definitions.hex_f4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.LimSmooth

theorem GlobalTheory.CompanionTheory.PresSobA.LimSmooth.tendstoLocallyUniformlyOn_frame {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} [Fintype ι] {A : ι → Mat n → CLof (Mat n) ℝ} (hA : ∀ p, ContinuousOn (A p) (GLs n))
    {u : ι → ℕ → Mat n → V} {U : ι → Mat n → V}
    (hu : ∀ p, TendstoUniformlyOn (u p) (U p) atTop (GLs n)) :
    TendstoLocallyUniformlyOn
      (fun (k : ℕ) (z : Mat n) => (∑ p, (A p z).smulRight (u p k z) : CLof (Mat n) V))
      (fun z => (∑ p, (A p z).smulRight (U p z) : CLof (Mat n) V)) atTop (GLs n) := by sorry
