-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.val_mul_le_of_cyclic_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:32.7473+00:00
-- url     : https://prove2.me/submissions/25fc9208-4a69-4f7d-bfbb-8fccf9bdfb78

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_3b.Thm_GlobalTheory_AvChartCompare_hasLen_le_of_surjective
import Theorems.hex_00.hex_f2.Thm_P2M_ReciprocityTheory_PGsh_Up_hasLen_coker_det__d6b912bda411
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
open Matrix
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R]
    [Algebra R C] (hv : v.Integers R) {B D : Type} [AddCommGroup B] [Module R B] [AddCommGroup D]
    [Module R D] (π : B →ₗ[R] D) (a : B) (hs : Function.Surjective π)
    (hk : ∀ b, π b = 0 → ∃ r : R, b = r • a) {x y : NNReal} (hB : HasLen v R B x)
    (hD : HasLen v R D y) (k : R) (hka : k • a = 0) : v (algebraMap R C k) * y ≤ x := by
  obtain ⟨m, d, ⟨e⟩, rfl⟩ := hD
  let ε : Fin m → D := fun j => e.symm (Pi.single j 1)
  choose b hb using fun j => hs (ε j)
  have hε : ∀ j, d j • ε j = 0 := by
    intro j
    have : d j • (Pi.single j 1 : (i : Fin m) → R ⧸ Ideal.span {d i}) = 0 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, Algebra.smul_def, mul_one,
          Ideal.Quotient.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      · simp [Pi.single_eq_of_ne hij]
    simp only [ε, ← map_smul, this, map_zero]
  have ht : ∀ j, ∃ t : R, d j • b j = t • a := fun j => hk _ (by rw [map_smul, hb, hε])
  choose t ht using ht
  let q : (Unit ⊕ Fin m → R) →ₗ[R] B := Fintype.linearCombination R (Sum.elim (fun _ => a) b)
  have hq : ∀ u, q u = u (Sum.inl ()) • a + ∑ j, u (Sum.inr j) • b j := by
    intro u
    simp [q, Fintype.linearCombination_apply, Fintype.sum_sum_type]
  have hqs : Function.Surjective q := by
    intro z
    have hz : ∃ r : Fin m → R, π z = ∑ j, r j • ε j := by
      refine ⟨fun j => Quotient.out (e (π z) j), e.injective ?_⟩
      funext i
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [ε, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
          Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
        exact (Ideal.Quotient.mk_out _).symm
      · intro l _ hl
        simp [ε, Pi.single_eq_of_ne (Ne.symm hl)]
      · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨r, hr⟩ := hz
    obtain ⟨r0, h0⟩ := hk (z - ∑ j, r j • b j) (by simp [map_sub, map_sum, hb, hr])
    refine ⟨Sum.elim (fun _ => r0) r, ?_⟩
    rw [hq]
    simp only [Sum.elim_inl, Sum.elim_inr, ← h0]
    abel
  let X : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) R :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => k) (Matrix.of fun (_ : Unit) j => - t j) 0
      (Matrix.diagonal d)
  have hdet : X.det = k * ∏ j, d j := by
    simp [X, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  have hqX : ∀ u, q (X *ᵥ u) = 0 := by
    intro u
    rw [hq]
    have h1 : (X *ᵥ u) (Sum.inl ()) = k * u (Sum.inl ()) + ∑ j, - t j * u (Sum.inr j) := by
      simp [X, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h2 : ∀ j, (X *ᵥ u) (Sum.inr j) = d j * u (Sum.inr j) := by
      intro j
      simp [X, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]
    simp only [h1, h2, add_smul, Finset.sum_smul, mul_comm k, mul_smul, hka, smul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_comm (d j), ht, smul_comm (u (Sum.inr j)) (t j), neg_smul]
    exact neg_add_cancel _
  have hle : LinearMap.range X.mulVecLin ≤ LinearMap.ker q := by
    rintro _ ⟨u, rfl⟩
    exact hqX u
  have hlen := hasLen_coker_det' v R hv (Unit ⊕ Fin m) X
  have := GlobalTheory.AvChartCompare.hasLen_le_of_surjective hv
    ((LinearMap.range X.mulVecLin).liftQ q hle)
    (by
      intro z
      obtain ⟨u, rfl⟩ := hqs z
      exact ⟨Submodule.Quotient.mk u, by simp⟩) hlen hB
  rw [hdet, map_mul, map_mul, map_prod, map_prod] at this
  exact this
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
