-- Prove2me | solution 1 for GlobalTheory.T.section_boundary_closed_and_codense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:20.374705+00:00
-- url     : https://prove2.me/submissions/841d4fae-7d5d-4a9a-89a3-0e9e17315967

import Mathlib
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_60.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncBoundaryCoordinateChartStatement
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
import Theorems.hex_b2.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Bdry_bdry_isClosed_dense_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsSection A L s → IsSNC A L s m W → IsClosed (bdry s) ∧ Dense (bdry s)ᶜ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl | exact GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl | (intros; apply GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl <;> assumption)
end _root_.GlobalTheory.T
