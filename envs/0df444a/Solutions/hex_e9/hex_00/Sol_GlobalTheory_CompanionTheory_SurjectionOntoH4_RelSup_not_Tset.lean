-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.not_Tset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:35.86158+00:00
-- url     : https://prove2.me/submissions/cc8db97a-2f8f-41f6-a195-3a9f7bc0b7ca

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {g : Gam n d} {D : Finset (E n d)} {S : Finset (Fin d)} (hT : Tset g D ⊆ S) {j : Fin d}
    (hj : j ∉ S) : 0 ≤ g (Sum.inr j) ∧ (Sum.inr j ∈ D → 1 ≤ g (Sum.inr j)) := by
  have h : j ∉ Tset g D := fun h => hj (hT h)
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt] at h
  refine ⟨h.1, fun hD => ?_⟩
  have h2 : g (Sum.inr j) ≠ 0 := fun h0 => h.2 h0 hD
  have h3 := h.1
  omega
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
