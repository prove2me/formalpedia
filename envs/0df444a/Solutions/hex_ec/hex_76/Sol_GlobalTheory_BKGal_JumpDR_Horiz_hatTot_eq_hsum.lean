-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.hatTot_eq_hsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:32:40.690876+00:00
-- url     : https://prove2.me/submissions/27913802-a136-44d3-bd6b-236956e377ed

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Theorems.hex_58.hex_b7.Thm_GlobalTheory_BKGal_JumpDR_Horiz_hatR_of_mem
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiVec_apply
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiMat_mem_RpiE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_BK_hat_add
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_BK_hat_coe_Rpi
import Theorems.hex_7e.hex_3b.Thm_GlobalTheory_BK_hat_mul
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_BK_hat_of_mem
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem Rpi_le_RpiE : Rpi O K l e ≤ RpiE O K l e := by
  unfold RpiE
  exact le_away _ _
private theorem hat_zero' : hat O l e (0 : K⟦X⟧) = 0 := by
  rw [hat_of_mem (l := l) (e := e) (zero_mem _)]
  exact map_zero _
private theorem hat_sum' {g : ι → K⟦X⟧} (s : Finset ι) :
    (∀ j ∈ s, g j ∈ RpiE O K l e) → hat O l e (∑ j ∈ s, g j) = ∑ j ∈ s, hat O l e (g j) := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hat_zero'
  · intro j s hj ih hg
    have h1 := hg j (Finset.mem_insert_self j s)
    have h2 : ∀ x ∈ s, g x ∈ RpiE O K l e := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      hat_add (l := l) (e := e) h1 (Subalgebra.sum_mem _ h2), ih h2]
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
end
end

set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution [NeZero a] (P : PhiMod O K l e a ι) {y : Vec K a ι}
    (hy : P.xiExt.symm y ∈ P.Mext (Rpi O K l e)) :
    P.hatTot y = hsum P (coordHat P y) (xiVec P) := by
  have hw : ∀ σ j, P.xiExt.symm y σ j ∈ Rpi O K l e := fun σ j => mem_vecs.1 (mem_tot.1 hy σ) j
  funext τ i
  show hat O l e (y τ i) = ∑ k, algebraMap _ _ (coordHat P y k τ) * P.hatTot (xiVec P k) τ i
  have hy' : y τ i = ∑ j, P.xiMat τ i j * P.xiExt.symm y τ j := by
    conv_lhs => rw [← P.xiExt.apply_symm_apply y]
    rw [P.xiExt_apply]
    rfl
  rw [hy', hat_sum' _ fun j _ => Subalgebra.mul_mem _ (xiMat_mem_RpiE P τ i j)
    (Rpi_le_RpiE (hw τ j))]
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : algebraMap _ _ (coordHat P y k τ) = hat O l e (P.xiExt.symm y τ (idx ι k)) := by
    show algebraMap _ _ (hatR O l e (P.xiExt.symm y τ (idx ι k))) = _
    rw [hatR_of_mem (hw τ _)]
    exact (hat_coe_Rpi (l := l) (e := e) ⟨_, hw τ _⟩).symm
  have e2 : P.hatTot (xiVec P k) τ i = hat O l e (P.xiMat τ i (idx ι k)) := by
    show hat O l e (xiVec P k τ i) = _
    rw [xiVec_apply]
  rw [e1, e2]
  exact (hat_mul (l := l) (e := e) (xiMat_mem_RpiE P τ i _) (Rpi_le_RpiE (hw τ _))).trans
    (mul_comm _ _)
end GlobalTheory.BKGal.JumpDR.Horiz
