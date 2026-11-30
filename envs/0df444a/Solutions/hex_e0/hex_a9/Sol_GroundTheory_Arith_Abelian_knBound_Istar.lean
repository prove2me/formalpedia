-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_Istar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:20.612683+00:00
-- url     : https://prove2.me/submissions/717a639a-7c5c-40d9-8170-54423fe7dc7e

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_5b.hex_d5.Thm_GroundTheory_Arith_Abelian_exists_not_pow_dvd
import Theorems.hex_77.hex_87.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_Istar_induction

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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : W.Δ ≠ 0) (hS : StageY π 2 W) : KNBound K W 4 := by
  obtain ⟨n, hn⟩ := exists_not_pow_dvd hπ hΔ
  exact kodairaNeron_bound_of_Istar_induction K hπ (n + 2) n 2 W le_rfl (by omega)
    (fun h => hn ((pow_dvd_pow π (by omega)).trans h)) hS
end GroundTheory.Arith.Abelian
