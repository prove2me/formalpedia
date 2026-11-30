-- Prove2me | Theorems.hex_3b.hex_95.Thm_GlobalTheory_CompanionTheory_SatakeBound_tendsto_coeff_mul_prod
-- name    : GlobalTheory.CompanionTheory.SatakeBound.tendsto_coeff_mul_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:15.644148+00:00
-- url     : https://prove2.me/theorems/3b952b8e-b6b4-5e69-9f66-3320f5dc93cb
-- title:
--   Satake Bound: tendsto coeff mul prod
-- statement:
--   The Satake Bound construction uses the tendsto coeff mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L20-L31

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffEqPowOfMulOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
open PowerSeries Filter Topology

theorem GlobalTheory.CompanionTheory.SatakeBound.tendsto_coeff_mul_prod (G : ℂ⟦X⟧) {ι : Type*} (s : Finset ι) (β : ι → ℂ)
    (h : Tendsto (fun j => coeff j G) atTop (𝓝 0)) :
    Tendsto (fun j => coeff j (G * ∏ k ∈ s, (1 - C (β k) * X))) atTop (𝓝 0) := by sorry
