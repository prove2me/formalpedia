-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.monL_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:22.906205+00:00
-- url     : https://prove2.me/submissions/1d6419d1-fac7-4fd5-b5ad-da2d93d78370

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
theorem _root_.solution {a : ℕ} (w : Fin a → Gam n d) : ∏ i, monL K (w i) = monL K (∑ i, w i) := by
  have key : ∀ s : Finset (Fin a), ∏ i ∈ s, monL K (w i) = monL K (∑ i ∈ s, w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact (monL_zero').symm
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, monL_add', ih]
  exact key _
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
