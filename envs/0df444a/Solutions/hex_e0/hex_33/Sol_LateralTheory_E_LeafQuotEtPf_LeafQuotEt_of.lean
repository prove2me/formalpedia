-- Prove2me | solution 1 for LateralTheory.E.LeafQuotEtPf.LeafQuotEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:02:02.163137+00:00
-- url     : https://prove2.me/submissions/10c581c3-4187-43da-b04b-79e55369be70

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
import Theorems.hex_e6.hex_02.Thm_LateralTheory_E_LeafQuotEtPf_bij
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
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf
namespace LateralTheory.E.LeafQuotEtPf
theorem _root_.solution : LateralTheory.E.LeafRoofEtPPf.LeafQuotEt := by
  intro d C B _ _ φ hφ
  let A := MvPolynomial (Fin d) C
  let _ : Algebra A B := φ.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp hφ
  have hI : (J0 d C).map (algebraMap A B) = LateralTheory.E.t_E6Cut.varIdeal φ := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  let e0 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (J0 d C)
  let e : (A ⧸ J0 d C) ⊗[A] B ≃+* B ⧸ LateralTheory.E.t_E6Cut.varIdeal φ :=
    ((Algebra.TensorProduct.comm A (A ⧸ J0 d C) B).toRingEquiv.trans e0.symm.toRingEquiv).trans
      (Ideal.quotEquivOfEq hI)
  have hg : (algebraMap (A ⧸ J0 d C) ((A ⧸ J0 d C) ⊗[A] B)).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.baseChange A B (A ⧸ J0 d C))
  have h1 : (e.toRingHom.comp (algebraMap (A ⧸ J0 d C) ((A ⧸ J0 d C) ⊗[A] B))).Etale :=
    RingHom.Etale.respectsIso.1 _ e hg
  have h2 := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (bij d C)) h1
  convert h2 using 1
  ext c
  simp only [RingHom.comp_apply]
  show _ = e (Ideal.Quotient.mk (J0 d C) (MvPolynomial.C c) ⊗ₜ[A] (1 : B))
  have : (Ideal.Quotient.mk (J0 d C) (MvPolynomial.C c) ⊗ₜ[A] (1 : B)) =
      (1 : A ⧸ J0 d C) ⊗ₜ[A] φ (MvPolynomial.C c) := by
    have h3 : Ideal.Quotient.mk (J0 d C) (MvPolynomial.C c) = (MvPolynomial.C c : A) • (1 : A ⧸ J0 d C) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have h4 : φ (MvPolynomial.C c) = (MvPolynomial.C c : A) • (1 : B) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [h3, h4, TensorProduct.smul_tmul]
  rw [this]
  show _ = Ideal.quotEquivOfEq hI (e0.symm (φ (MvPolynomial.C c) ⊗ₜ[A] (1 : A ⧸ J0 d C)))
  have h5 : e0.symm (φ (MvPolynomial.C c) ⊗ₜ[A] (1 : A ⧸ J0 d C)) = Ideal.Quotient.mk _ (φ (MvPolynomial.C c)) := by
    rw [AlgEquiv.symm_apply_eq]
    simp [e0]
    rfl
  rw [h5]
  rfl
end LateralTheory.E.LeafQuotEtPf
