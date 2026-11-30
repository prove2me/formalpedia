-- Prove2me | solution 1 for Formalism.L2.Th1.B.KFin.kernel_stable_of_integral_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:06.105293+00:00
-- url     : https://prove2.me/submissions/d2a3cd87-0217-41e0-b9cd-cc3792e7668e

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_f7.hex_70.Thm_Formalism_L2_Th1_B_KFin_norm_coe
import Theorems.hex_c9.hex_b0.Thm_Formalism_L2_Th1_B_KFin_nle_sub
import Theorems.hex_18.hex_92.Thm_Formalism_L2_Th1_B_KFin_nle_mul
import Theorems.hex_ae.hex_01.Thm_P2M_Formalism_L2_Th1_B_KFin_unit_sq__71fb56e55117
import Theorems.hex_70.hex_23.Thm_Formalism_L2_Th1_B_KFin_mem_kernel_subgroup_iff_norm
import Theorems.hex_aa.hex_18.Thm_Formalism_L2_Th1_B_KFin_lattice_point_in_kernel_subgroup
import Theorems.hex_7d.hex_f6.Thm_Formalism_L2_Th1_B_KFin_kernel_subgroup_add_mem
import Theorems.hex_07.hex_0b.Thm_Formalism_L2_Th1_B_KFin_kernel_subgroup_neg_mem
import Theorems.hex_fe.hex_80.Thm_Formalism_L2_Th1_B_KFin_norm_b2_div_twelve_le_four
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_fd.hex_3e.Thm_Formalism_L2_Th1_F_isogenyP
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)
namespace Formalism.L2.Th1.B.KFin
theorem _root_.solution (hK : KernelIntegral) : KernelStableUnderMultiplier := by
  intro L ι W hU hW ha1 α b hα hmul hb hnb t ht
  have hK' := hK L ι W hU hW ha1 α b hα hmul hb hnb
  by_cases htL : t ∈ L.lattice
  · exact lattice_point_in_kernel_subgroup hU _ (hmul t htL)
  have hαt : α * t ∉ L.lattice := fun h => hK' t h htL ht
  obtain ⟨S, hS⟩ := Formalism.L2.Th1.F.kerRepsExist L α hα hmul
  have hiso := Formalism.L2.Th1.F.isogenyP L α S hα hmul hS t hαt
  have hP : ∀ P ∈ S, ‖ι (L.weierstrassP P) - W.b₂ / 12‖ ≤ 1 := by
    intro P hPS
    exact not_lt.1 (mt (mem_kernel_subgroup_iff_norm hU P (hS.1 P hPS).2).2 (hK' P (hS.1 P hPS).1 (hS.1 P hPS).2))
  have htP : ∀ P ∈ S, ‖ι (L.weierstrassP (t + P)) - W.b₂ / 12‖ ≤ 1 := by
    intro P hPS
    have hn : ¬ InFormalGroupPoints (ptW 2 L ι W (t + P)) := by
      intro H
      apply hK' P (hS.1 P hPS).1 (hS.1 P hPS).2
      have e : P = (t + P) + -t := by ring
      rw [e]
      exact kernel_subgroup_add_mem hU hW _ _ H (kernel_subgroup_neg_mem hU hW _ ht)
    have hl : t + P ∉ L.lattice := fun h => hn (lattice_point_in_kernel_subgroup hU _ h)
    exact not_lt.1 (mt (mem_kernel_subgroup_iff_norm hU _ hl).2 hn)
  have h := congrArg ι hiso
  simp only [map_mul, map_pow, map_add, map_sum, map_sub] at h
  rw [hb] at h
  rw [mem_kernel_subgroup_iff_norm hU _ hαt]
  rw [mem_kernel_subgroup_iff_norm hU _ htL] at ht
  by_contra hle
  rw [not_lt] at hle
  have hB : ‖(((b : ℚ_[2]) : ℂ_[2]))‖ ≤ 1 := by
    rw [norm_coe]; exact le_of_eq hnb
  have hsum : ‖∑ P ∈ S, ((ι (L.weierstrassP (t + P)) - W.b₂ / 12) -
      (ι (L.weierstrassP P) - W.b₂ / 12))‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun P hPS => nle_sub (htP P hPS) (hP P hPS))
  have hc : ‖(1 - (((b : ℚ_[2]) : ℂ_[2])) ^ 2) * (W.b₂ / 12)‖ ≤ 1 := by
    rw [norm_mul]
    have h1 := unit_sq' b hnb
    have h2 := norm_b2_div_twelve_le_four hW
    nlinarith [norm_nonneg (1 - (((b : ℚ_[2]) : ℂ_[2])) ^ 2), norm_nonneg (W.b₂ / 12)]
  have e : ι (L.weierstrassP t) - W.b₂ / 12 =
      (((b : ℚ_[2]) : ℂ_[2])) ^ 2 * (ι (L.weierstrassP (α * t)) - W.b₂ / 12)
        - (1 - (((b : ℚ_[2]) : ℂ_[2])) ^ 2) * (W.b₂ / 12)
        - ∑ P ∈ S, ((ι (L.weierstrassP (t + P)) - W.b₂ / 12) -
            (ι (L.weierstrassP P) - W.b₂ / 12)) := by
    have e2 : ∑ P ∈ S, ((ι (L.weierstrassP (t + P)) - W.b₂ / 12) -
        (ι (L.weierstrassP P) - W.b₂ / 12)) =
        ∑ P ∈ S, (ι (L.weierstrassP (t + P)) - ι (L.weierstrassP P)) :=
      Finset.sum_congr rfl (fun P _ => by ring)
    rw [e2]
    linear_combination -h
  rw [e] at ht
  have : ‖(((b : ℚ_[2]) : ℂ_[2])) ^ 2 * (ι (L.weierstrassP (α * t)) - W.b₂ / 12)
        - (1 - (((b : ℚ_[2]) : ℂ_[2])) ^ 2) * (W.b₂ / 12)
        - ∑ P ∈ S, ((ι (L.weierstrassP (t + P)) - W.b₂ / 12) -
            (ι (L.weierstrassP P) - W.b₂ / 12))‖ ≤ 1 := by
    refine nle_sub (nle_sub (nle_mul ?_ hle) hc) hsum
    rw [pow_two]
    exact nle_mul hB hB
  exact absurd ht (not_lt.2 this)
end Formalism.L2.Th1.B.KFin
