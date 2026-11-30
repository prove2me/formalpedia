-- Prove2me | solution 1 for P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:37.245551+00:00
-- url     : https://prove2.me/submissions/0ce4e709-cd21-4c0e-a8cc-5ae31db19b5a

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {𝒪 : Type*} [CommRing 𝒪] (K : Type*) [Field K] [Algebra 𝒪 K]
    (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] : W.Δ ≠ 0 := by
  intro h
  have := (W.map (algebraMap 𝒪 K)).isUnit_Δ
  rw [map_Δ, h, map_zero] at this
  exact not_isUnit_zero this
end GroundTheory.Arith.Abelian
