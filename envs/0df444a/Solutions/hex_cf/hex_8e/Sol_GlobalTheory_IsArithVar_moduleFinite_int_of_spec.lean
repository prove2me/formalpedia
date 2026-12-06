-- Prove2me | solution 1 for GlobalTheory.IsArithVar.moduleFinite_int_of_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:11.172612+00:00
-- url     : https://prove2.me/submissions/b33e60d3-89ff-49b1-bcd9-ffe1e95286e0

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_36.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFinite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
namespace IsArithVar
theorem _root_.solution : ∀ (k : Type) [CommRing k] (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'],
    IsArithVar (spMap (algebraMap k k')) 0 → Module.Finite ℤ k' := by
  intro k _ k' _ _ _ hX
  obtain ⟨N, j, _, hj⟩ := hX.isProjOver
  have := isProper_str k N
  have : IsProper (spMap (algebraMap k k')) := hj ▸ inferInstance
  have : IsFinite (spMap (Int.castRingHom k)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hX.finite)
  have hf : IsFinite (spMap (algebraMap k k') ≫ spMap (Int.castRingHom k)) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  rw [← Spec.map_preimage (spMap (algebraMap k k') ≫ _), IsFinite.SpecMap_iff,
    RingHom.ext_int (Spec.preimage (spMap (algebraMap k k') ≫ spMap (Int.castRingHom k))).hom
      (algebraMap ℤ k'), RingHom.finite_algebraMap] at hf
  exact hf
end IsArithVar
end GlobalTheory
