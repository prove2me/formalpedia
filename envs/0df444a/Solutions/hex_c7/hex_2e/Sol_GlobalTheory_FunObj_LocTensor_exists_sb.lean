-- Prove2me | solution 1 for GlobalTheory.FunObj.LocTensor.exists_sb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:15:46.043298+00:00
-- url     : https://prove2.me/submissions/b1001f00-e521-43a1-a686-be08edbec847

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_52.hex_8f.Thm_GlobalTheory_FunObj_LocTensor_exists_cosets
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PlaceVec_natCast_mul_eq_zero
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.FunObj.LocTensor
theorem _root_.solution (hS : ΛS.FG) (hT : ΛT.FG) {e : AE D} (he : e * e = e) {Y : Type} (F : WO S T → Y → ℂ) {k : ℕ} (hk : 0 < k)
    (h1 : ∀ u ∈ latO S T ΛS ΛT fun _ => True, ∀ t y, F (t + k • u) y = F t y)
    (h2 : ∀ t y, IsHalf e t → F t y ≠ 0 → k • t ∈ latO S T ΛS ΛT fun _ => True) :
    ∃ (ι : Type) (s : Finset ι) (a : ι → WO S T → ℂ) (r : ι → WO S T),
      (∀ i ∈ s, IsSBHalf e (latO S T ΛS ΛT fun _ => True) (a i)) ∧ ∀ t y, IsHalf e t → F t y = ∑ i ∈ s, a i t * F (r i) y := by
  obtain ⟨R, hR, hR'⟩ := GlobalTheory.LatFinMod.latO_finite_mod D S T _ _ hS hT (fun _ => True) (k * k) (mul_pos hk hk)
  have tf : Function.Injective fun t : WO S T => k • t := fun x y h => Matrix.ext fun i j =>
    sub_eq_zero.1 (GlobalTheory.PlaceVec.natCast_mul_eq_zero k _ hk (by
      rw [mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact sub_eq_zero.2 (congrFun (congrFun h i) j)))
  obtain ⟨ι, s, a, r, h3, h4⟩ := exists_cosets _ (half S T e) tf (hR.image fun r => e • r) (fun t ht => by
    obtain ⟨r, hr, u, hu, htr⟩ := hR' t ht.1
    refine ⟨_, ⟨r, hr, rfl⟩, e • u, ⟨GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ e
      (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, he])) u hu,
      (mem_half S T).2 (by rw [smul_smul, he])⟩, ?_⟩
    rw [← (mem_half S T).1 ht.2, htr, smul_add, smul_comm e (k * k) u]) F h1 fun t y ht => h2 t y ((isHalf_iff S T).2 ht)
  exact ⟨ι, s, a, r, fun i hi => ⟨fun t ht => (isHalf_iff S T).2 ((h3 i hi).1 t ht).1, k, hk,
    fun u hu hu' => (h3 i hi).2 u ⟨hu, (isHalf_iff S T).1 hu'⟩, fun t ht => ((h3 i hi).1 t ht).2⟩,
    fun t y ht => h4 t y ((isHalf_iff S T).1 ht)⟩
end GlobalTheory.FunObj.LocTensor
