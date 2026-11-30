-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelFlagPf.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:57:41.192591+00:00
-- url     : https://prove2.me/submissions/2eed0e1d-5cef-4b47-bd5b-3196edc12806

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_CompanionTheory_GelFlagPf_mem_iff_repr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.GelFlagPf
theorem _root_.solution (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hle : W₁ ≤ W₂) :
    ∃ (P : Mat n) (blk : Fin n → ℕ), IsUnit P ∧ (∀ a, blk a ≤ 2) ∧
      (∀ v, v ∈ W₁ ↔ ∀ a, 0 < blk a → (P⁻¹ *ᵥ v) a = 0) ∧
      (∀ v, v ∈ W₂ ↔ ∀ a, 1 < blk a → (P⁻¹ *ᵥ v) a = 0) := by
  classical
  obtain ⟨S₁, hS₁W, -, hWS₁, hi₁⟩ := exists_linearIndepOn_id_extension (K := ℂ) (s := ∅)
    (t := (W₁ : Set (Fin n → ℂ))) (linearIndepOn_empty _ _) (Set.empty_subset _)
  obtain ⟨S₂, hS₂W, h12, hWS₂, hi₂⟩ := exists_linearIndepOn_id_extension (t := (W₂ : Set (Fin n → ℂ))) hi₁
    (hS₁W.trans hle)
  obtain ⟨S₃, -, h23, hWS₃, hi₃⟩ := exists_linearIndepOn_id_extension (t := Set.univ) hi₂ (Set.subset_univ _)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun x : S₃ => (x : Fin n → ℂ))) := by
    intro v _
    have := hWS₃ (Set.mem_univ v)
    simpa using this
  let b₀ : Module.Basis S₃ ℂ (Fin n → ℂ) := Module.Basis.mk hi₃ hsp
  have hcard : Nat.card S₃ = n := by
    rw [← Module.finrank_eq_nat_card_basis b₀]; simp
  haveI : Finite S₃ := Module.Finite.finite_basis b₀
  let e : S₃ ≃ Fin n := Finite.equivFinOfCardEq hcard
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := b₀.reindex e
  have hb : ∀ a, b a = (e.symm a : Fin n → ℂ) := by
    intro a; simp [b, b₀]
  have himg : ∀ S : Set (Fin n → ℂ), S ⊆ S₃ → b '' {a | (e.symm a : Fin n → ℂ) ∈ S} = S := by
    intro S hS
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hb]; exact ha
    · intro hv
      exact ⟨e ⟨v, hS hv⟩, by simpa using hv, by simp [hb]⟩
  let blk : Fin n → ℕ := fun a =>
    if (e.symm a : Fin n → ℂ) ∈ S₁ then 0 else if (e.symm a : Fin n → ℂ) ∈ S₂ then 1 else 2
  let P : Mat n := (Pi.basisFun ℂ (Fin n)).toMatrix b
  let P' : Mat n := b.toMatrix (Pi.basisFun ℂ (Fin n))
  have hPP' : P * P' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hP'P : P' * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hinv : P⁻¹ = P' := Matrix.inv_eq_right_inv hPP'
  have hrepr : ∀ v, P⁻¹ *ᵥ v = b.repr v := by
    intro v
    rw [hinv]
    have h : b.toMatrix (Pi.basisFun ℂ (Fin n)) *ᵥ ((Pi.basisFun ℂ (Fin n)).repr v) = b.repr v :=
      Module.Basis.toMatrix_mulVec_repr _ _ v
    have e : ⇑((Pi.basisFun ℂ (Fin n)).repr v) = v := by ext i; simp
    rw [e] at h
    exact h
  have hW₁ : W₁ = Submodule.span ℂ (b '' {a | (e.symm a : Fin n → ℂ) ∈ S₁}) := by
    rw [himg S₁ (h12.trans h23)]
    exact le_antisymm hWS₁ (Submodule.span_le.2 hS₁W)
  have hW₂ : W₂ = Submodule.span ℂ (b '' {a | (e.symm a : Fin n → ℂ) ∈ S₂}) := by
    rw [himg S₂ h23]
    exact le_antisymm hWS₂ (Submodule.span_le.2 hS₂W)
  refine ⟨P, blk, ⟨⟨P, P', hPP', hP'P⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro a
    simp only [blk]
    split_ifs <;> omega
  · intro v
    rw [mem_iff_repr b _ W₁ hW₁, hrepr]
    refine forall_congr' fun a => ?_
    have : 0 < blk a ↔ (e.symm a : Fin n → ℂ) ∉ S₁ := by
      simp only [blk]
      split_ifs <;> simp_all
    simp [this]
  · intro v
    rw [mem_iff_repr b _ W₂ hW₂, hrepr]
    refine forall_congr' fun a => ?_
    have : 1 < blk a ↔ (e.symm a : Fin n → ℂ) ∉ S₂ := by
      simp only [blk]
      split_ifs with h1 h2
      · simp [h12 h1]
      · simp [h2]
      · simp [h2]
    simp [this]
end GlobalTheory.CompanionTheory.GelFlagPf
