-- Prove2me | solution 1 for GlobalTheory.PolFan.StrictData.strictWith_of_ratCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:04:55.269374+00:00
-- url     : https://prove2.me/submissions/b036d999-44c9-41f8-8d59-a6fbcb76c4c0

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Theorems.hex_70.hex_66.Thm_GlobalTheory_PolFan_StrictData_evalZ_nsmul
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_PolFan_StrictData_mem_ratCone
import Theorems.hex_04.hex_fe.Thm_GlobalTheory_PolFan_StrictData_ratCone_le
import Theorems.hex_f5.hex_8a.Thm_GlobalTheory_PolFan_StrictData_mem_ratCone_of_eq_sum
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PolFan_StrictData_le_of_mem_closure
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
theorem _root_.solution (hP : IsPolyFanOn bar φ X) {m n N : ℕ} {ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ}
    {u : Fin m → LinearMap.BilinForm ℤ X} {v : Fin n → LinearMap.BilinForm ℤ X} (hu : StrictWith bar φ N ℓ u)
    (hub : ∀ j, u j ∈ balForms bar X) (hup : ∀ j y, 0 ≤ u j y y) (hvb : ∀ i, v i ∈ balForms bar X)
    (hvp : ∀ i y, 0 ≤ v i y y) (hvu : ∀ i, v i ∈ ratCone u) (huv : ∀ j, u j ∈ ratCone v) :
    StrictWith bar φ N ℓ v := by
  refine ⟨fun i => ?_, hu.2.1, fun β hβ hp he => ?_⟩
  · obtain ⟨k, hk, hkv⟩ := mem_ratCone.1 (hvu i)
    have h1 := (le_of_mem_closure hP hu hub hup hkv).2.2
    rw [map_nsmul, evalZ_nsmul hP (hvb i) (hvp i)] at h1
    have h2 := hu.2.1 (v i) (hvb i) (hvp i)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1' : (k : ℝ) * ℓ (v i) ≤ k * (N * φ.evalZ (v i)) := by
      have : ((k • ℓ (v i) : ℤ) : ℝ) = (k : ℝ) * ℓ (v i) := by push_cast [nsmul_eq_mul]; ring
      rw [this] at h1; linarith
    have h3 : (ℓ (v i) : ℝ) ≤ N * φ.evalZ (v i) := le_of_mul_le_mul_left h1' hk'
    exact le_antisymm h3 h2
  · obtain ⟨k, c, hk, hkc⟩ := hu.2.2 β hβ hp he
    obtain ⟨k', hk', hmem⟩ := mem_ratCone.1 (ratCone_le huv (mem_ratCone_of_eq_sum hk c hkc))
    obtain ⟨c', hc'⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.1 hmem
    exact ⟨k', c', hk', hc'⟩
end GlobalTheory.PolFan.StrictData
