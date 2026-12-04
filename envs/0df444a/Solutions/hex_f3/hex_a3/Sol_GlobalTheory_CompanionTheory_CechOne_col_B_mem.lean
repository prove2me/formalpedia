-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechOne.col_B_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:52:42.337208+00:00
-- url     : https://prove2.me/submissions/93e42c16-34d6-42cb-84e6-24b497f82cf8

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
variable (A : Sy.{w} R ι)
namespace GlobalTheory.CompanionTheory.CechOne
theorem _root_.solution {p q : ℕ} (x : (dcx A).X p q) (h : x ∈ ((dcx A).col p).B q) (i) : x i ∈ (A.K (ent i)).B q := by
  cases q with
  | zero =>
    have h0 : x = 0 := h
    rw [h0]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨c i, rfl⟩
end GlobalTheory.CompanionTheory.CechOne
