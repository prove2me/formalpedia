-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.gEval_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:48.79013+00:00
-- url     : https://prove2.me/submissions/cd7c7176-4562-4d43-ba2c-f0380bb7cede

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_a8.hex_40.Thm_Scott1980_Neighborhood_Exercise717_gMap_rel
import Theorems.hex_fe.hex_ad.Thm_Scott1980_Neighborhood_Exercise717_pair_lt_pair_of_lt_le
import Theorems.hex_e8.hex_6f.Thm_Scott1980_Neighborhood_Exercise717_gStep_gamma
import Theorems.hex_af.hex_b7.Thm_Scott1980_Neighborhood_Exercise717_gStep_leaf
import Theorems.hex_cd.hex_d4.Thm_Scott1980_Neighborhood_Exercise717_gStep_node
import Theorems.hex_1d.hex_a7.Thm_Scott1980_Neighborhood_Exercise717_gEval_pair
import Theorems.hex_aa.hex_98.Thm_Scott1980_Neighborhood_Exercise717_listGet_rtbl_gEval
import Theorems.hex_40.hex_98.Thm_Scott1980_Neighborhood_Exercise717_gEval_out
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_64.hex_11.Thm_Domain_Recursive_le_pair_left
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_c5.hex_d2.Thm_Scott1980_Neighborhood_Proposition77_pairSharpMap_rel
import Theorems.hex_46.hex_14.Thm_Scott1980_Neighborhood_Proposition77_proj0Map_rel
import Theorems.hex_f3.hex_ad.Thm_Scott1980_Neighborhood_Proposition77_proj1Map_rel
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.Proposition77.pairSharpMap_rel
attribute [local simp] Scott1980.Neighborhood.Proposition77.proj0Map_rel
attribute [local simp] Scott1980.Neighborhood.Proposition77.proj1Map_rel
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X


attribute [local simp] Scott1980.Neighborhood.Exercise717.gMap_rel

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)
set_option maxHeartbeats 1000000
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution (hD : ∀ X, D.mem X → X.Nonempty)
    (P : ComputablePresentation D) (Q : ComputablePresentation E)
    (hEq : ∀ m, fe (Nat.pair m mIdx) = 1 ↔ Q.X m = E.master) (hMidx : Q.X mIdx = E.master)
    (hU : ∀ a m, (∃ i, fU (Nat.pair i (Nat.pair a m)) = 1) ↔ u.rel (P.X a) (Q.X m))
    (hV : ∀ k1 k2 m, (∃ i, fV (Nat.pair i (Nat.pair (Nat.pair k1 k2) m)) = 1) ↔
        v.rel (prodNbhd (Q.X k1) (Q.X k2)) (Q.X m)) :
    ∀ n Z, GRel u v (Vsharp D P n) Z →
      ∃ cert, (gEval fe fU fV mIdx (Nat.pair n cert)).unpair.1 = 1
        ∧ Q.X cert.unpair.1 = Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z hg
    rcases nat_shape n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · -- n = 0
      rw [Vsharp_zero] at hg
      have hZ := gRel_gamma_inv hD hg
      refine ⟨Nat.pair mIdx (Nat.pair 0 0), ?_, ?_⟩
      · rw [gEval_pair, gStep_gamma, unpair_pair_fst, unpair_pair_fst]
        exact (hEq mIdx).mpr hMidx
      · rw [unpair_pair_fst, hMidx, hZ]
    · -- n = 2a+1
      rw [Vsharp_odd] at hg
      have hu := gRel_embZero_inv hD hg
      obtain ⟨e, he⟩ := Q.surj (u.rel_cod hu)
      rw [← he] at hu
      obtain ⟨wit, hwit⟩ := (hU a e).mpr hu
      refine ⟨Nat.pair e (Nat.pair wit 0), ?_, ?_⟩
      · rw [gEval_pair, gStep_leaf, unpair_pair_fst, unpair_pair_snd, unpair_pair_fst,
          unpair_pair_fst]
        exact hwit
      · rw [unpair_pair_fst]; exact he
    · -- n = 2a+2
      rw [Vsharp_even] at hg
      obtain ⟨Z₁, Z₂, hg1, hg2, hvrel⟩ := gRel_embPair_inv hD hg
      obtain ⟨certL, hokL, heqL⟩ := ih a.unpair.1 (by have := unpair_fst_le a; omega) Z₁ hg1
      obtain ⟨certR, hokR, heqR⟩ := ih a.unpair.2 (by have := unpair_snd_le a; omega) Z₂ hg2
      obtain ⟨e, he⟩ := Q.surj (v.rel_cod hvrel)
      rw [← heqL, ← heqR, ← he] at hvrel
      obtain ⟨wit, hwit⟩ := (hV certL.unpair.1 certR.unpair.1 e).mpr hvrel
      refine ⟨Nat.pair e (Nat.pair wit (Nat.pair certL certR)), ?_, ?_⟩
      · rw [gEval_pair, gStep_node, unpair_pair_fst]
        have hcertL : certL ≤ Nat.pair e (Nat.pair wit (Nat.pair certL certR)) :=
          le_trans (Domain.Recursive.le_pair_left _ _)
            (le_trans (le_pair_right wit _) (le_pair_right e _))
        have hcertR : certR ≤ Nat.pair e (Nat.pair wit (Nat.pair certL certR)) :=
          le_trans (le_pair_right _ _)
            (le_trans (le_pair_right wit _) (le_pair_right e _))
        have hlt1 : Nat.pair a.unpair.1 certL < Nat.pair (2 * a + 2)
            (Nat.pair e (Nat.pair wit (Nat.pair certL certR))) :=
          pair_lt_pair_of_lt_le (by have := unpair_fst_le a; omega) hcertL
        have hlt2 : Nat.pair a.unpair.2 certR < Nat.pair (2 * a + 2)
            (Nat.pair e (Nat.pair wit (Nat.pair certL certR))) :=
          pair_lt_pair_of_lt_le (by have := unpair_snd_le a; omega) hcertR
        simp only [unpair_pair_fst, unpair_pair_snd]
        rw [listGet_rtbl_gEval fe fU fV mIdx hlt1, listGet_rtbl_gEval fe fU fV mIdx hlt2,
          gEval_out, gEval_out]
        rw [show (gEval fe fU fV mIdx (Nat.pair a.unpair.1 certL)).unpair.1 = 1 from hokL,
          show (gEval fe fU fV mIdx (Nat.pair a.unpair.2 certR)).unpair.1 = 1 from hokR]
        simp only [Nat.one_mul]
        exact hwit
      · rw [unpair_pair_fst]; exact he
end Scott1980.Neighborhood.Exercise717
