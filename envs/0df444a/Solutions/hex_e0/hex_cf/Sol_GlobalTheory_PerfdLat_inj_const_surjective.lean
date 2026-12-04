-- Prove2me | solution 1 for GlobalTheory.PerfdLat.inj_const_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:32.165728+00:00
-- url     : https://prove2.me/submissions/2b6b974d-8a9c-4b9d-8d94-b991f611905f

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution : Function.Surjective (inj D (ConstTate.ofConst (eps S))) := fun m => by
  obtain ⟨a, ha⟩ := (D.l_bijective S).2 (D.map S _ _ (PDivGroup.mu p S.R).bidual.hom m)
  have h : dualChar (const p S.R) (constGen p S.R) = (PDivGroup.mu p S.R).bidual.inv := by
    rw [← dualHom_constHom, show constHom _ (constGen p S.R) = 𝟙 _ by
      rw [← LinearEquiv.eq_symm_apply, constHom_symm_apply, tateMap_id], dualHom_id, Category.id_comp]
  refine ⟨fun _ => a, (inj_apply ..).trans ((Fin.sum_univ_one _).trans ?_)⟩
  change a • D.map S _ _ (dualChar (const p S.R) (constGen p S.R)) (D.l S) = m
  rw [h, ← map_smul, ← LinearMap.toSpanSingleton_apply, ha, ← LinearMap.comp_apply, ← D.map_comp, Iso.inv_hom_id,
    D.map_id, LinearMap.id_apply]
end GlobalTheory.PerfdLat
