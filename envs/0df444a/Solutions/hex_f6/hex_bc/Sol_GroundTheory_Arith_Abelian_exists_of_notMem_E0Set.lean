-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_of_notMem_E0Set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:40.534579+00:00
-- url     : https://prove2.me/submissions/ad2dc0b9-5c30-4340-96d9-825243a1ca8a

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff
import Theorems.hex_ee.hex_85.Thm_GroundTheory_Arith_Abelian_dvd_of_singular_origin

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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ∣ W.a₆)
    {P : (curveK K W).Point} (hP : P ∉ E0Set K W) :
    ∃ (x y : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)), P = .some _ _ h ∧
      W.toAffine.Equation x y ∧ π ∣ x ∧ π ∣ y := by
  obtain ⟨x, y, h, rfl, hs⟩ := (notMem_E0Set_iff K W P).1 hP
  have he := equation_of_map K W h.1
  exact ⟨x, y, h, rfl, he, dvd_of_singular_origin W hπ h3 h4 h6 he hs⟩
end GroundTheory.Arith.Abelian
