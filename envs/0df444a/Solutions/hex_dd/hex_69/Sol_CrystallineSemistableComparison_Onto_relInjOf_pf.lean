-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.relInjOf_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:40.205158+00:00
-- url     : https://prove2.me/submissions/769ff722-6781-4b6b-b89e-e3bd5ac5a3dc

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
import Theorems.hex_1e.hex_8b.Thm_CrystallineSemistableComparison_Onto_ri_glob
import Theorems.hex_b8.hex_ff.Thm_CrystallineSemistableComparison_Onto_optU_cover
import Theorems.hex_f9.hex_51.Thm_CrystallineSemistableComparison_Onto_relInj_loc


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hTop : TopRes) : RelInjOf := by
  intro hSL hMV hCD hZR hCL hCB hIso K _ _ W Z Y q _ _ i π _ D d hd hB a n z hz hrel hnull
  obtain ⟨B⟩ := hB
  classical
  haveI := B.closed
  have hQ : Cosieve (On q i) := (hSL K W Z Z q i (𝟙 Z)).2.1
  have hQ' : Cosieve (On (π ≫ q) (pullback.snd i π)) :=
    (hSL K (pullback i π) Y Y (π ≫ q) (pullback.snd i π) (𝟙 Y)).2.1
  exact ri_glob hSL hMV hCD hZR hTop q i π (Option B.ι) (optU B) (optU_cover B) hQ hQ'
    (fun S hS a h h' k => relInj_loc hSL hIso hCL hCB K W Z Y q i π D d hd B hQ hQ' S hS a h h' k) a n z hz hrel hnull
end CrystallineSemistableComparison.Onto
