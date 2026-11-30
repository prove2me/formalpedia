-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_eq_sum_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:09.700429+00:00
-- url     : https://prove2.me/submissions/e1b0ba28-1f10-4036-b727-53b2413b0028

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_f7.hex_4e.Thm_GroundTheory_Automorphic_Measures_integral_mul_prod_eq
import Theorems.hex_41.hex_c3.Thm_GroundTheory_Automorphic_integral_eq_smul_finsum_coset
import Theorems.hex_3c.hex_fe.Thm_P2M_GroundTheory_Automorphic_Parabolic_exists_blockUpper_mul_integralGL__7c8211cc1088


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure]
    (μP : Measure (blockUpper F n β)) [μP.IsHaarMeasure]
    (μK : Measure (integralGL F n)) [μK.IsHaarMeasure] {r : ℕ}
    [Fintype (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n))]
    {f : GL (Fin n) F → ℂ} (hf : Integrable f μG)
    (hr : ∀ g, ∀ k ∈ congruenceSubgroup F n r, f (g * k) = f g)
    (hint : ∀ y ∈ integralGL F n,
      Integrable (fun p : blockUpper F n β => f ((p : GL (Fin n) F) * y)) μP) :
    μG.real (integralGL F n) •
      (μK.real ((congruenceSubgroup F n r).subgroupOf (integralGL F n) : Set (integralGL F n)) •
        ∑ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
          ∫ p, f ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) ∂μP) =
      (μP.real (Subtype.val ⁻¹' (integralGL F n : Set (GL (Fin n) F))) * μK.real Set.univ) •
        ∫ g, f g ∂μG := by
  classical
  have : BorelSpace (integralGL F n) := Subtype.borelSpace _
  have : CompactSpace (integralGL F n) :=
    isCompact_iff_compactSpace.1 (isCompact_integralGL F n)
  have hLo : IsOpen (((congruenceSubgroup F n r).subgroupOf (integralGL F n) : Subgroup (integralGL F n)) : Set (integralGL F n)) :=
    (isOpen_congruenceSubgroup F n r).preimage continuous_subtype_val
  have hLc : IsCompact (((congruenceSubgroup F n r).subgroupOf (integralGL F n) : Subgroup (integralGL F n)) : Set (integralGL F n)) :=
    (Subgroup.isClosed_of_isOpen _ hLo).isCompact
  rw [← Measures.integral_mul_prod_eq (blockUpper F n β) (integralGL F n)
    (Measures.isClosed_blockUpper F n β) (isOpen_integralGL F n) (isCompact_integralGL F n)
    (fun g => exists_blockUpper_mul_integralGL' g) μG μP μK hf]
  congr 1
  have hinner : ∀ p : blockUpper F n β, ∫ k, f ((p : GL (Fin n) F) * k) ∂μK =
      μK.real (((congruenceSubgroup F n r).subgroupOf (integralGL F n) : Subgroup (integralGL F n)) : Set (integralGL F n)) •
        ∑ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
        f ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) := by
    intro p
    have := integral_eq_smul_finsum_coset μK ⟨(congruenceSubgroup F n r).subgroupOf (integralGL F n), hLo⟩ hLc
      (f := fun k : integralGL F n => f ((p : GL (Fin n) F) * k))
      (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
      (fun k l hl => by
        show f ((p : GL (Fin n) F) * ((k * l : integralGL F n) : GL (Fin n) F)) =
          f ((p : GL (Fin n) F) * (k : GL (Fin n) F))
        rw [Subgroup.coe_mul, ← mul_assoc]
        exact hr _ _ (Subgroup.mem_subgroupOf.1 hl))
    rw [this, finsum_eq_sum_of_fintype]
    rfl
  simp_rw [hinner]
  rw [integral_smul, integral_finsetSum _ fun q _ => hint _ (q.out).2]
end GroundTheory.Automorphic.GodementJacquet
