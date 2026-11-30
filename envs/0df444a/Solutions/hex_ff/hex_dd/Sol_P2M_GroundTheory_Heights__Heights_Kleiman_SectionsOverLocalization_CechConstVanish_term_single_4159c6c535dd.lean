-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:30:44.413443+00:00
-- url     : https://prove2.me/submissions/212fcee5-30b6-4921-803d-803a5a640f40

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution {n : ℕ} (f : Cell K ι n → V) (I : ∀ k, Finset (ι k)) (k : K) (i : ι k)
    (hI : I k = {i})
    [Decidable ((∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n)] :
    (if h : (∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n then
      faceSign I k i • f ⟨Function.update I k ((I k).erase i), h⟩ else 0) = 0 := by
  rw [dif_neg]
  intro h
  have := h.1 k
  rw [Function.update_self, hI] at this
  simp at this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
