-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.min_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:38.408748+00:00
-- url     : https://prove2.me/submissions/23eb7f72-4849-4f11-b5cb-9deb4584fef7

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
theorem _root_.solution {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y + min x (-y) + (min (-x) y + min (-x) (-y)) = -2 * max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_right (by omega : -y ≤ x), min_eq_left (by omega : -x ≤ y),
      min_eq_right (by omega : -y ≤ -x), max_eq_right h]
    ring
  · rw [min_eq_right h, min_eq_right (by omega : -y ≤ x), min_eq_left (by omega : -x ≤ y),
      min_eq_left (by omega : -x ≤ -y), max_eq_left h]
    ring
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
