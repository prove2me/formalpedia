-- Prove2me | solution 1 for GlobalTheory.PolFan.StrictData.mem_ratCone_of_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:57.993742+00:00
-- url     : https://prove2.me/submissions/dd59bf21-3f6d-43b2-9d8b-9a6704cef5b1

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_PolFan_StrictData_mem_ratCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.PolFan.StrictData
theorem _root_.solution {m : ℕ} {u : Fin m → LinearMap.BilinForm ℤ X} {β : LinearMap.BilinForm ℤ X} {k : ℕ}
    (hk : 0 < k) (c : Fin m → ℕ) (h : k • β = ∑ i, c i • u i) : β ∈ ratCone u :=
  mem_ratCone.2 ⟨k, hk, by
    rw [h]; exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _⟩
end GlobalTheory.PolFan.StrictData
