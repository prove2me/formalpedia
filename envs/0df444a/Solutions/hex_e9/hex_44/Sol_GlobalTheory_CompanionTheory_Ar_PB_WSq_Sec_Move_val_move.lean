-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.val_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:38.397182+00:00
-- url     : https://prove2.me/submissions/528f6357-5460-47d7-a7a8-5f00b774715b

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_52.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Scal_main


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution {M : FlagModel y Ψ N j} {zb : (Σ k, baseIdx ι M.blk k) → ℂ} (hz : zb ∈ mcPts (mCoordIdeal M.x))
    {ζ : NonPluckerBlocks M.blk → ℂ} (hζ : ∀ k, ζ k ≠ 0) {c : K → ℂ} (hc : ∀ k : NonPluckerBlocks M.blk, c k.1 = ζ k)
    {z : (Σ k, ι k) → ℂ} (hb : basePart M.blk z = zb) (s : M.Ω) :
    valAt M.x s (basePart M.blk fun q : Σ k, ι k => c q.1 * z q) = valAt M.x s zb := by
  have e : basePart M.blk (fun q : Σ k, ι k => c q.1 * z q) = fun q : Σ k, baseIdx ι M.blk k => ζ q.1 * zb q := by
    subst hb
    funext q
    show c q.1.1 * z ⟨q.1.1, q.2⟩ = ζ q.1 * z ⟨q.1.1, q.2⟩
    rw [hc]
  rw [e]
  exact ((GlobalTheory.CompanionTheory.Ar.PB.StepW.TorusAct.main _ _ _ M.x zb ζ hζ).2 hz).2 s
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
