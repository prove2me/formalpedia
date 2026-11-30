-- Prove2me | solution 1 for GlobalTheory.LB.exists_isGen_iff_nonempty_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:27.278666+00:00
-- url     : https://prove2.me/submissions/3de96cc3-8d49-40b9-939a-d264a99539d8

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_47.hex_58.Thm_GlobalTheory_LB_exists_isGen_iff_isFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) :
    (∃ t : LB.Gen L, t.IsGen) ↔ Nonempty (unitMod X ≅ toMod L) := by
  refine ⟨fun ⟨t, ht⟩ => ⟨unitIso hL t ht⟩, fun ⟨φ⟩ => (exists_isGen_iff_isFrame hL).2 ?_⟩
  have h : IsFrame (F := unitMod X) (U := ⊤) (1 : Γ(X, ⊤)) := fun V h => by
    have : (fun a : Γ(X, V) => a • (unitMod X).presheaf.map (homOfLE h).op (1 : Γ(X, ⊤))) =
        fun a : Γ(X, V) => a := funext fun a => by
      change a * resG X h 1 = a
      rw [map_one, mul_one]
    rw [this]
    exact Function.bijective_id
  exact ⟨_, h.app φ⟩
end GlobalTheory.LB
