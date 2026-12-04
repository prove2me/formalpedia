-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.TopK.creq_annq_topq_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:18:52.168562+00:00
-- url     : https://prove2.me/submissions/c9c8aac3-149c-4353-ae44-47369d06ebe6

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Theorems.hex_b1.hex_5e.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_creq_annq
import Theorems.hex_68.hex_cd.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_topq_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.PairMult.TopK
theorem _root_.solution {lev : Fin n → ℕ} {l : Lt n} (x : V) (h : l ∈ omQ lev) :
    creq l (annq l (topq lev x)) = topq lev x := by
  funext B
  rw [creq_annq]
  split_ifs with hB
  · rfl
  · have hne : B ≠ omQ lev := fun e => hB (e ▸ h)
    rw [topq_app, if_neg hne]
end GlobalTheory.CompanionTheory.PairMult.TopK
