-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.pull_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:33.830303+00:00
-- url     : https://prove2.me/submissions/d269f332-73e0-428b-bde4-799396a23355

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RKillOf3
open Pb HT CH
universe u v w
variable {K : Type} [Field K] {Z Y : Scheme.{0}}
theorem solution {W : Scheme.{0}} (hS : SiteLaws) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z) (π : Y ⟶ Z) {a n : ℕ}
    {z : CH.Cn (G q a) n} (hz : z ∈ relS (G q a) (On q i) n) :
    pullC π rfl a n z ∈ relS (G (π ≫ q) a) (On (π ≫ q) (pullback.snd i π)) n := by
  exact fun s hs => by
    have h0 := hz (s ⋙ (smS π rfl).G) (((hS K W Z Y q i π).2.2.2.2.2 (s.obj 0)).1 hs)
    show (morG π rfl a).τ _ (z (s ⋙ (smS π rfl).G)) = 0
    rw [h0, map_zero]
