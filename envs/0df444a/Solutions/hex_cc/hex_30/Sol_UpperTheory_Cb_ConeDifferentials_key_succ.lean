-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.key_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:33.796744+00:00
-- url     : https://prove2.me/submissions/13110138-07ab-491d-a229-af2b5db818d9

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_c3.hex_1f.Thm_UpperTheory_Cb_ConeDifferentials_d_gen
import Theorems.hex_f5.hex_75.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
import Theorems.hex_f3.hex_e9.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306
import Theorems.hex_68.hex_01.Thm_UpperTheory_Cb_ConeDifferentials_Lh_gen
import Theorems.hex_a7.hex_26.Thm_P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0
import Theorems.hex_da.hex_22.Thm_P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0
import Theorems.hex_12.hex_9c.Thm_UpperTheory_Cb_ConeDifferentials_cone_congr
import Theorems.hex_46.hex_7d.Thm_UpperTheory_Cb_ConeDifferentials_L_good
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (R : Type) [CommRing R]
    (hπ : ∀ n (s : Sx (hoc Z) (n+1) T) i, π n (((hoc Z).δ i).app T s) = π (n+1) s)
    {n : ℕ} (s : Sx (hoc Z) (n+1) T) (h : Good Z f π e s) :
    (((((chainsP R).obj (hoc Z)).d (n+2) (n+1)).app W).hom (L Z f π e R (n+1) s)) +
      Lh Z f π e R n (((((chainsP R).obj (hoc Z)).d (n+1) n).app T).hom (gen (hoc Z) (n+1) T s)) =
    gen (hoc Z) (n+1) W (rs Z f s) := by
  rw [L_good Z f π e R h, d_gen, Fin.sum_univ_succ, d_gen, map_sum, cone_δ_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, map_zsmul, Lh_gen]
  rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro j _
  have hg := good_δ Z f π e hπ h j
  rw [L_good Z f π e R hg, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero,
    cone_δ_succ Z (rs Z f s) _ _ j (under Z (rs Z f s) _ h.some j)]
  congr 2
  apply cone_congr
  · exact (rs_δ Z f s j).symm
  · rw [hπ]
end UpperTheory.Cb.ConeDifferentials
