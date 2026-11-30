-- Prove2me | solution 1 for O3.anchor_radius_le_two_minimizerDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:09.668616+00:00
-- url     : https://prove2.me/submissions/69645626-42fa-44ee-bf30-cd38719c31e7

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_c8.hex_f8.Thm_O3_anchorAccepted_radius


set_option autoImplicit true
open O3
open Stage3Anchor
namespace O3
theorem _root_.solution {d : ℕ} {p : ℝ}
    (P : AdmissibleInstance d p)
    (hGpos : 0 < lpNorm (conjugateExponent p) (P.grad P.x0))
    {D : ℝ} {y : Vec d}
    (haccept : AnchorTest P.f P.x0
      (lpNorm (conjugateExponent p) (P.grad P.x0)) D y) :
    D ≤ 2 * P.radius := by
  let G := lpNorm (conjugateExponent p) (P.grad P.x0)
  let distances : Set ℝ :=
    (fun x : Vec d ↦ lpNorm p (x - P.x0)) '' MinimizerSet P.f
  have hfirst : FirstOrderConvex P.f P.grad :=
    firstOrderConvex_of_coordinateGradient P.convex P.gradient_spec
  have hdistances : distances.Nonempty := P.minimizer_nonempty.image _
  have hhalf : D / 2 ≤ sInf distances := by
    apply le_csInf hdistances
    intro r hr
    rcases hr with ⟨xstar, hxstar, rfl⟩
    have hDx := anchorAccepted_radius P.p_gt_one hfirst hxstar
      (rfl : G = lpNorm (conjugateExponent p) (P.grad P.x0)) hGpos
      (le_refl (lpNorm p (xstar - P.x0))) haccept
    linarith
  change D ≤ 2 * minimizerDistance p P.f P.x0
  change D ≤ 2 * sInf distances
  linarith
end O3
