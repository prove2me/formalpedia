-- Prove2me | solution 1 for GlobalTheory.CutDet.exists_homs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:05:19.650621+00:00
-- url     : https://prove2.me/submissions/20fb7a11-80da-4ad1-98d2-7fbfb24eeec1

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
namespace GlobalTheory.CutDet
theorem _root_.solution (hinj : Function.Injective (algebraMap O K)) {X ι ρ τ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype τ] [DecidableEq τ]
    (A : Subalgebra O (X → Matrix ι ι O)) (π : X)
    (P : Matrix (ρ ⊕ τ) ι K) (Q : Matrix ι (ρ ⊕ τ) K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (ψρ : (X → Matrix ι ι O) → Matrix ρ ρ O) (ψχ : τ → (X → Matrix ι ι O) → O)
    (h : ∀ a ∈ A, P * (a π).map (algebraMap O K) * Q = Matrix.fromBlocks ((ψρ a).map (algebraMap O K)) 0 0
      (Matrix.diagonal fun j => algebraMap O K (ψχ j a))) :
    (∃ f : A →ₐ[O] Matrix ρ ρ O, ∀ a, f a = ψρ a) ∧ ∀ j, ∃ f : A →ₐ[O] O, ∀ a, f a = ψχ j a := by
  have uniq : ∀ (b b' : Matrix ρ ρ O) (c c' : τ → O),
      Matrix.fromBlocks (b.map (algebraMap O K)) 0 0 (Matrix.diagonal fun j => algebraMap O K (c j)) =
      Matrix.fromBlocks (b'.map (algebraMap O K)) 0 0 (Matrix.diagonal fun j => algebraMap O K (c' j)) →
      b = b' ∧ ∀ j, c j = c' j := by
    intro b b' c c' hh
    obtain ⟨h1, -, -, h2⟩ := Matrix.fromBlocks_inj.1 hh
    exact ⟨Matrix.map_injective hinj h1, fun j => hinj (congrFun (Matrix.diagonal_injective h2) j)⟩
  have hmul : ∀ a b : A, ψρ (a * b) = ψρ a * ψρ b ∧ ∀ j, ψχ j (a * b) = ψχ j a * ψχ j b := by
    intro a b
    refine uniq _ _ (fun j => ψχ j (a * b)) (fun j => ψχ j a * ψχ j b) ?_
    have h1 : P * ((a * b : X → Matrix ι ι O) π).map (algebraMap O K) * Q =
        (P * (a.1 π).map (algebraMap O K) * Q) * (P * (b.1 π).map (algebraMap O K) * Q) := by
      rw [Pi.mul_apply, Matrix.map_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
    rw [← h _ (A.mul_mem a.2 b.2), h1, h _ a.2, h _ b.2, Matrix.fromBlocks_multiply]
    simp [Matrix.map_mul]
  have hadd : ∀ a b : A, ψρ (a + b) = ψρ a + ψρ b ∧ ∀ j, ψχ j (a + b) = ψχ j a + ψχ j b := by
    intro a b
    refine uniq _ _ (fun j => ψχ j (a + b)) (fun j => ψχ j a + ψχ j b) ?_
    rw [← h _ (A.add_mem a.2 b.2), Pi.add_apply, Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul,
      h _ a.2, h _ b.2, Matrix.fromBlocks_add]
    simp [Matrix.map_add]
  have halg : ∀ c : O, ψρ (algebraMap O _ c) = algebraMap O _ c ∧ ∀ j, ψχ j (algebraMap O _ c) = c := by
    intro c
    refine uniq _ _ (fun j => ψχ j (algebraMap O _ c)) (fun _ => c) ?_
    have h1 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], (algebraMap O (Matrix κ κ O) c).map (algebraMap O K) =
        algebraMap O K c • (1 : Matrix κ κ K) := by
      intro κ _ _
      ext i j
      by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, hij]
    rw [← h _ (A.algebraMap_mem c), Pi.algebraMap_apply, h1, h1, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hPQ, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.smul_one_eq_diagonal,
      Matrix.smul_one_eq_diagonal]
    simp
  refine ⟨⟨{ toFun := fun a => ψρ a
             map_one' := by simpa using (halg 1).1
             map_mul' := fun a b => (hmul a b).1
             map_zero' := by simpa using (halg 0).1
             map_add' := fun a b => (hadd a b).1
             commutes' := fun c => (halg c).1 }, fun _ => rfl⟩, fun j =>
    ⟨{ toFun := fun a => ψχ j a
       map_one' := by simpa using (halg 1).2 j
       map_mul' := fun a b => (hmul a b).2 j
       map_zero' := by simpa using (halg 0).2 j
       map_add' := fun a b => (hadd a b).2 j
       commutes' := fun c => (halg c).2 j }, fun _ => rfl⟩⟩
end GlobalTheory.CutDet
