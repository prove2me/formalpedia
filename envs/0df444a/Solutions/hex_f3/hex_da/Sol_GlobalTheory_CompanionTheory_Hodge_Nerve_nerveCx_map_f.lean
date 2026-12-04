-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_map_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:38.224565+00:00
-- url     : https://prove2.me/submissions/b3967a80-84b1-4a17-8e59-1b13e971265f

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
theorem _root_.solution {G G' : C ⥤ ModuleCat.{0} R} (φ : G ⟶ G') (n : ℕ) (f : NC G n) (c : Fin (n + 1) ⥤ C) :
    (show NC G' n from ((nerveCx.map φ).f n).hom f) c = (φ.app _).hom (f c) := rfl
end GlobalTheory.CompanionTheory.Hodge.Nerve
