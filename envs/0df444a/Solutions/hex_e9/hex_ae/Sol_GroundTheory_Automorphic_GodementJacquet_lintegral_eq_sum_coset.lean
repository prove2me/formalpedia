-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:21.562254+00:00
-- url     : https://prove2.me/submissions/d9926c78-e32d-450b-9bc1-2003f5c1dd55

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure H) [μ.IsMulLeftInvariant] (L : Subgroup H)
    (hL : IsOpen (L : Set H)) [Fintype (H ⧸ L)] {u : H → ℝ≥0∞}
    (hu : ∀ h, ∀ l ∈ L, u (h * l) = u h) :
    ∫⁻ h, u h ∂μ = μ L * ∑ q : H ⧸ L, u q.out := by
  classical
  have hdec : ∀ h, u h = ∑ q : H ⧸ L, ((q.out • (L : Set H)).indicator fun _ => u q.out) h := by
    intro h
    rw [Finset.sum_eq_single (QuotientGroup.mk h : H ⧸ L)]
    · obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L h
      rw [Set.indicator_of_mem, hl, hu h l l.2]
      rw [hl]
      exact ⟨l⁻¹, inv_mem l.2, by simp [smul_eq_mul, mul_assoc]⟩
    · intro q _ hq
      rw [Set.indicator_of_notMem]
      rintro ⟨l, hl, rfl⟩
      apply hq
      rw [← QuotientGroup.out_eq' q]
      exact (QuotientGroup.eq.2 (by simpa using hl)).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  calc ∫⁻ h, u h ∂μ
      = ∫⁻ h, ∑ q : H ⧸ L, ((q.out • (L : Set H)).indicator fun _ => u q.out) h ∂μ :=
        lintegral_congr hdec
    _ = ∑ q : H ⧸ L, ∫⁻ h, ((q.out • (L : Set H)).indicator fun _ => u q.out) h ∂μ :=
        lintegral_finsetSum _ fun q _ => measurable_const.indicator (hL.smul _).measurableSet
    _ = ∑ q : H ⧸ L, u q.out * μ L := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [lintegral_indicator_const (hL.smul _).measurableSet, measure_smul]
    _ = μ L * ∑ q : H ⧸ L, u q.out := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
end GroundTheory.Automorphic.GodementJacquet
