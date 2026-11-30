-- Prove2me | solution 1 for GlobalTheory.Et.Small.good_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:09.733136+00:00
-- url     : https://prove2.me/submissions/2dca341d-dfdd-4d78-a759-504508a9d719

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_60.hex_69.Thm_GlobalTheory_Et_Small_good_pushforward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
set_option backward.isDefEq.respectTransparency.types false
namespace GlobalTheory.Et.Small
theorem _root_.solution (X : Scheme.{0}) :
    Good ((Scheme.ProEt.forget X).sheafPushforwardContinuous Ab.{1} (Scheme.ProEt.topology X)
      (Scheme.proetaleTopology.over X)) := by
  have : (Scheme.ProEt.forget X).IsCocontinuous (Scheme.ProEt.topology X) (Scheme.proetaleTopology.over X) := by
    have h : Scheme.ProEt.topology X =
        (Scheme.ProEt.forget X).restrictedTopology (Scheme.proetaleTopology.over X) :=
      MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology _
        Scheme.proetalePrecoverage_le_precoverage_weaklyEtale
    rw [h]
    infer_instance
  refine good_pushforward _ _ _ fun U => ?_
  have : AB5OfSize.{0, 1} Ab.{1} := AB5OfSize_of_univLE.{0, 1, 1, 1} _
  infer_instance
end GlobalTheory.Et.Small
