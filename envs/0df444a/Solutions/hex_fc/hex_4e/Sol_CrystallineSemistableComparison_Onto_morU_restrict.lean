-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.morU_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:19:01.720506+00:00
-- url     : https://prove2.me/submissions/8265dc6e-5126-4431-b32c-2b239a020d3d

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
    {U : ObjectProperty C} {U' : ObjectProperty C'} (hU : ∀ T, U' T → U (m.G.obj T)) (n : ℕ) (z : CH.Cn F n) :
    (morU m hU).pullC n ((CH.Mor.restrict F U.ι).pullC n z) = (CH.Mor.restrict F' U'.ι).pullC n (m.pullC n z) := rfl
end CrystallineSemistableComparison.Onto
