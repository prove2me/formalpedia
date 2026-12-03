-- Prove2me | Theorems.hex_16.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_lowRead_eq
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.lowRead_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:35.176319+00:00
-- url     : https://prove2.me/theorems/161af5bd-9f0b-514a-b914-36b34d47078a
-- title:
--   Read: low Read eq
-- statement:
--   The Read construction uses the low Read eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFourth.lean#L207-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFourth.lean#L207-L227

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.lowRead_eq {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hzb : zb ∈ mcPts (mCoordIdeal M.x)) (hG : M.GoodAt F (mCoordIdeal zb)) {h : Ψ → Matrix (Fin N) (Fin N) ℂ}
    {τ' : Ψ} (hg : IsBlockDiag j (h τ')) (hd : (h τ').det ≠ 0) {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsLowerUni X)
    (hXd : IsBlockDiag j X) {a' b' : Fin N} (hlt : b' < a') (hblk : ((a' : ℕ) < N - j ↔ (b' : ℕ) < N - j))
    {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, M.blk (τ', stepOf N j b') = some k → ∀ m : ι k, z ⟨k, m⟩ =
      ∑ I, valAt M.x (F.u ⟨k, m⟩ I) zb * minorIJ (h τ' * X) I (stepCols N j (stepOf N j b'))) :
    lowRead M F zb h z τ' a' b' = X a' b' := by sorry
