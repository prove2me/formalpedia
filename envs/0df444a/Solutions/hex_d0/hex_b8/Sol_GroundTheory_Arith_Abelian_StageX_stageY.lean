-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.StageX.stageY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:10.739131+00:00
-- url     : https://prove2.me/submissions/c46133e1-f38f-40e7-8a5e-fcaaced8edb6

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar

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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
namespace StageX
theorem _root_.solution {j : ℕ} (h : StageX π j W) : StageY π j W :=
  ⟨h.1, h.2.1, (pow_dvd_pow π (by omega)).trans h.2.2.1, h.2.2.2.1,
    (pow_dvd_pow π (by omega)).trans h.2.2.2.2⟩
end StageX
end GroundTheory.Arith.Abelian
