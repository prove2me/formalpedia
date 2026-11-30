-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chart_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:47:25.367606+00:00
-- url     : https://prove2.me/submissions/79962755-8d8a-443b-83cf-baf860fe76f3

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_9d.hex_b0.Thm_P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {c d : κ} (hc : x c ≠ 0) (hd : x d ≠ 0) :
    Spec.map (CommRingCat.ofHom (chartVal (coord (o := o) (x := x) c) (unit_coord hc))) ≫
        Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos =
      Spec.map (CommRingCat.ofHom (chartVal (coord (o := o) (x := x) d) (unit_coord hd))) ≫
        Proj.awayι (grading o x) (coord d) (coord_mem d) one_pos := by
  have hv : IsUnit (ev (coord (o := o) (x := x) c * coord d)) := by
    rw [map_mul]
    exact (unit_coord hc).mul (unit_coord hd)
  rw [specMap_chartVal_awayι (coord_mem c) one_pos (coord_mem d) rfl (unit_coord hc) hv,
    specMap_chartVal_awayι (coord_mem d) one_pos (coord_mem c) (mul_comm _ _) (unit_coord hd) hv]
end GlobalTheory.CompanionTheory.Ar.ClSch
