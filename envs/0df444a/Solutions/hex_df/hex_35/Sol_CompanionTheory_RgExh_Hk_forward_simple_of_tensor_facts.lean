-- Prove2me | solution 1 for CompanionTheory.RgExh.Hk.forward_simple_of_tensor_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:52:29.098157+00:00
-- url     : https://prove2.me/submissions/0905d860-f9eb-4ebb-a6f1-f241687625b8

import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_c0.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InfinitesimalCharacterStatementStatement
import Definitions.hex_a4.hex_36.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_SimpleBackwardTransfer_FwdSimpleOfb
import Theorems.hex_44.hex_cd.Thm_CompanionTheory_RgExh_Hk_fsb_simple_of_back
import Theorems.hex_9d.hex_b2.Thm_GlobalTheory_T_InfinitesimalCharacterStatement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli (tensVd eeVd)
variable {n : ℕ}
namespace CompanionTheory.RgExh.Hk
theorem _root_.solution : QdetTens → BackStable → DualFacts → Unit → FwdSimple := by
  intro hQ hB hD hU n X χ s hX hSc h1 h2 h3
  have hXc : HasChar X χ := ⟨1, fun Y => by rw [pow_one, hSc Y, sub_self]⟩
  refine fsb_simple_of_back hD X (step X (χ s)) (χ + Pi.single s 1) s (χ s + 1) (by simp) hX
    (GlobalTheory.T.InfinitesimalCharacterStatement n X χ s hXc) ?_ ?_ (hB n _ _) (hU n X χ s hB hSc h1 h2 h3)
  · intro t ht
    simpa [Pi.single_apply, ht] using h1 t
  · intro r
    by_cases hr : r = s
    · subst hr
      simp
    · simpa [Pi.single_apply, hr] using h2 r hr
end CompanionTheory.RgExh.Hk
