-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.morU_resU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:18:59.354799+00:00
-- url     : https://prove2.me/submissions/9046d904-081c-41e9-aa17-19bdb7812593

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf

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
universe u v u' v'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R))
    {U V : ObjectProperty C} {U' V' : ObjectProperty C'} (hV : V ≤ U) (hV' : V' ≤ U') (hU : ∀ T, U' T → U (m.G.obj T))
    (hVV : ∀ T, V' T → V (m.G.obj T)) (n : ℕ) (x : CH.Cn (U.ι ⋙ F) n) :
    (morU m hVV).pullC n ((resU F hV).pullC n x) = (resU F' hV').pullC n ((morU m hU).pullC n x) := rfl
end CrystallineSemistableComparison.Onto
