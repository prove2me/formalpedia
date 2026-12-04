-- Prove2me | solution 1 for GlobalTheory.T.isUnit_stalk_transition_pulledBack_flagFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:31:45.693943+00:00
-- url     : https://prove2.me/submissions/511a7c5f-e6a7-4697-a989-ccbcdd2dd544

import Mathlib
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFrames
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_90.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFramesStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_1e.hex_00.Thm_GlobalTheory_FlagPush_Dbl_transition_par_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → ∀ z : W.Z, ∀ A₁ ∈ E'.S (W.p₁ z), ∀ A₂ ∈ E'.S (W.p₂ z), Par 0 (algebraMap (W.Z.presheaf.stalk z) W.Z.functionField).range (A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) := by
  first | exact @GlobalTheory.FlagPush.Dbl.transition_par_stalk | exact GlobalTheory.FlagPush.Dbl.transition_par_stalk | (intros; apply GlobalTheory.FlagPush.Dbl.transition_par_stalk <;> assumption)
end _root_.GlobalTheory.T
