-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.proposition5_of_three_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T20:59:57.002491+00:00
-- url     : https://prove2.me/submissions/28ee6e93-cac7-443c-99ca-977f19af6f69

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Theorems.hex_fd.hex_34.Thm_Formalism_MainNotions_Proposition5Numerics_proposition5_at_of_three_parts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hP : RestPick D CLa Ck Crk Cdeg)
    (hM : RestMemb D CLa Ck Crk Cdeg) (hN : RestNum D CLa Ck Crk Cdeg) : Proposition5Gram D CLa Ck Crk Cdeg 26 2 24 60 := by
  intro hA
  obtain ⟨CDn, C₁, h1, h2, hP'⟩ := hP hA
  obtain ⟨C₂, h3, hM'⟩ := hM hA
  obtain ⟨CDm, C₃, h4, h5, hN'⟩ := hN hA
  refine ⟨CDn + 2 * CDm + 1, max (max C₁ C₂) (max C₃ (CDn + 3 * CDm)), by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left h2), fun C hC => ?_⟩
  have c1 : C₁ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have c2 : C₂ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have c3 : C₃ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have c4 : CDn + 3 * CDm ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have c5 : 0 ≤ C := le_trans h2.le c1
  exact proposition5_at_of_three_parts C CDn CDm CLa h1.le h4.le (by linarith) (hP' C c1) (hM' C c2) (hN' C c3)
end Formalism.MainNotions.Proposition5Numerics
