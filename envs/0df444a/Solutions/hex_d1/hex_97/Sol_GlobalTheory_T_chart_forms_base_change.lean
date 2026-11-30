-- Prove2me | solution 1 for GlobalTheory.T.chart_forms_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:33.706161+00:00
-- url     : https://prove2.me/submissions/99bb809e-a8f5-4af7-956a-56ed530dd715

import Mathlib
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_45.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChangeStatement
import Theorems.hex_70.hex_b3.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_isBaseChange_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} {A : Type} [CommRing A] [Algebra K A] (C : ChartRings K A n d) {S : Finset (Fin d)} (θ : R0 K n d S →ₐ[K] C.R S) (hθ : ∀ b, θ (poly n K S b) = toR C S (phi C b)), IsBaseChange (Aa C) (thetaLin C θ hθ) → ∀ a : ℕ, IsBaseChange (Aa C) (psi C θ hθ a) := by
  first | exact @GlobalTheory.CompanionTheory.SurjectionOntoH4.isBaseChange_psi | exact GlobalTheory.CompanionTheory.SurjectionOntoH4.isBaseChange_psi | (intros; apply GlobalTheory.CompanionTheory.SurjectionOntoH4.isBaseChange_psi <;> assumption)
end _root_.GlobalTheory.T
