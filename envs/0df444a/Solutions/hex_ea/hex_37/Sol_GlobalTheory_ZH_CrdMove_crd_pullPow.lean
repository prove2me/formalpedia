-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.crd_pullPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:10.711622+00:00
-- url     : https://prove2.me/submissions/fdbb8ee1-ab56-434f-81f1-0ac7c5176510

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution {L : LB X} {N : ℕ} (g : Y ⟶ X) (t : I → (lbPow L N).Sec) {x : Sp R ⟶ Y} {v : I → R}
    (h : Crd _ (fun i => pullPow g (t i)) x v) : Crd (lbPow L N) t (x ≫ g) v := by
  obtain ⟨l, c, hl, hv⟩ := h
  refine ⟨fun _ => l 0, c, fun p _ => pow_chart_le L N g l (hl trivial), fun i => ?_⟩
  rw [hv i]
  exact congrArg (fun r => (c : R) * r) (valR_appLE x g _ _ (pow_chart_le L N g l) hl ((t i).f fun _ => l 0))
end GlobalTheory.ZH.CrdMove
