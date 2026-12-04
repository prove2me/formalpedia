-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.bij_resU_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:41.942313+00:00
-- url     : https://prove2.me/submissions/fb78c92d-33f4-4245-979e-a03ae7e9ba7d

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_13.hex_94.Thm_CrystallineSemistableComparison_Onto_sq_pull_eq_resU
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) {Q Q' : ObjectProperty (Thick (smFun Z q))} (h : Q' ≤ Q)
    (a n : ℕ) (hb : Function.Bijective (((incl h).sq (incl_fil h (a : ℤ)) (incl_fil h ((a : ℤ) + 1))).pull n)) :
    Function.Bijective ((resU (G q a) h).pull n) := by
  refine ⟨fun x y hxy => hb.1 ?_, fun y => ?_⟩
  · rw [sq_pull_eq_resU q h a n x, sq_pull_eq_resU q h a n y]
    exact hxy
  · obtain ⟨x, hx⟩ := hb.2 y
    exact ⟨x, (sq_pull_eq_resU q h a n x).symm.trans hx⟩
end CrystallineSemistableComparison.Onto
