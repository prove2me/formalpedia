-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLin.RankIdeal.projMat_map_mulVec_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:08:48.750959+00:00
-- url     : https://prove2.me/submissions/027cc5cd-d14d-4526-bcf9-73ab092b7bcd

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvector
import Theorems.hex_28.hex_15.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_algebraMap_map_mulVec
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_mul_mulVec_of_scal
import Theorems.hex_2b.hex_c5.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_sub_mulVec_of_scal
import Theorems.hex_23.hex_7d.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_sum_mulVec_of_scal
import Theorems.hex_2f.hex_48.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_list_prod_mulVec_of_fix
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_comaxC_spec
import Theorems.hex_e7.hex_16.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_uInv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
namespace GlobalTheory.UPel.HT.LieLin.RankIdeal
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (B : Type) [CommRing B]
    (βB : R →+* B) (n : ℕ) (M : 𝓞 D.F →+* Matrix (Fin n) (Fin n) B) (K : Type) [CommRing K] (g : B →+* K)
    (i : Fin D.a) (v : Fin n → K), (∀ c : 𝓞 D.F, (M c).map g *ᵥ v = g (βB (b.t i c)) • v) →
      (projMat b βB M i).map g *ᵥ v = v := by
  intro p _ D R _ b B _ βB n M K _ g i v hv
  have hα : ∀ j, j ≠ i → (alphaMat b βB M i j).map g *ᵥ v = v := by
    intro j hj
    have hij : i ≠ j := fun h => hj h.symm
    unfold alphaMat
    rw [Finsupp.sum, map_sum_mulVec_of_scal g v _ _
      (fun x => g (βB (comaxC b i j x)) * (g (βB (b.t i x)) - g (βB (b.t j x))))
      (fun x _ => map_mul_mulVec_of_scal g v (algebraMap_map_mulVec g v _)
        (map_sub_mulVec_of_scal g v (hv x) (algebraMap_map_mulVec g v _)))]
    have hs := congrArg (fun y => g (βB y)) (comaxC_spec b hij)
    simp only [Finsupp.sum, map_sum, map_mul, map_sub, map_one] at hs
    rw [hs, one_smul]
  have hlast := map_mul_mulVec_of_scal g v (algebraMap_map_mulVec g v (βB (uInv b)))
    (map_sub_mulVec_of_scal g v (hv D.ω) (algebraMap_map_mulVec g v (βB ((D.tr : R) - b.ρ))))
  have h1 : g (βB (uInv b)) * (g (βB (b.t i D.ω)) - g (βB ((D.tr : R) - b.ρ))) = 1 := by
    have hu := congrArg (fun y => g (βB y)) (uInv_mul b)
    simp only [map_mul, map_sub, map_one, map_intCast, map_ofNat] at hu ⊢
    rw [b.t_ω]
    linear_combination hu
  rw [h1, one_smul] at hlast
  unfold projMat
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hlast]
  refine map_list_prod_mulVec_of_fix g v _ ?_
  intro X hX
  rw [List.mem_ofFn] at hX
  obtain ⟨j, rfl⟩ := hX
  split_ifs with h
  · rw [Matrix.map_one _ (map_zero g) (map_one g), Matrix.one_mulVec]
  · exact hα j h
end GlobalTheory.UPel.HT.LieLin.RankIdeal
