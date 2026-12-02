-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.capU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:12.14415+00:00
-- url     : https://prove2.me/submissions/cab40390-fb6e-4589-a1df-072a2b8041c4

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Theorems.hex_95.hex_f9.Thm_CrystallineSemistableComparison_Onto_inU_inf_iff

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hSL : SiteLaws) {K : Type} [CommRing K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    {ι : Type} [DecidableEq ι] (f : ι → Z.Opens) (S : Finset ι) (hS : S.Nonempty) :
    capU (fun o => inU q (f o)) S = inU q (S.inf f) := by
  funext T
  apply propext
  rw [inU_inf_iff hSL q f S T]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨o, ho⟩ := hS
    exact ⟨⟨o, h o ho⟩, h⟩
end CrystallineSemistableComparison.Onto
