-- Prove2me | solution 2 for GlobalTheory.SymChain.RowShift.phi_add_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:35.039917+00:00
-- url     : https://prove2.me/submissions/9f80d236-eef7-47ec-8fe8-038d5cb28ff2

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
import Theorems.hex_3d.hex_76.Thm_GlobalTheory_SymChain_RowShift_extZ_add_row
import Theorems.hex_0e.hex_ab.Thm_GlobalTheory_SymChain_RowShift_coords_typeFrame
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_StepData_TypeDatum_intM_of_Phi_ne_zero
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_StepData_standardOrderExtendedBasis_apply_low_block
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
namespace GlobalTheory.SymChain.RowShift
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s κ : ℕ) (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t], S.Pattern t → ∀ (j c : ℕ) (H : j + c = s) (q : Fin c), q.val + 1 ≤ S.ρ → ∀ (x : Matrix (XIx (Fin κ) t (j + 1) ⊕ Fin c) (XIx (Fin κ) t j ⊕ Fin (c + 1)) k), (∀ s', x (Sum.inr q) (Sum.inl s') = 0) → ∀ v : XIx (Fin κ) t j → k, (S.T t).Phi j c H (x + Matrix.of fun r s' => if r = Sum.inr q then Sum.elim v 0 s' else 0) = if ∀ s', valuation k ((((S.ϖ ^ (q.val + 1))⁻¹ : kˣ) : k) * v s') ≤ 1 then (S.T t).Phi j c H x else 0 := by
  intro k _ _ _ _ s κ S t _ _ hP j c H q hq x hx v
  let o := stdOrd (Fin κ) t (l := s + 1) (j + 1) c (by omega)
  let o' := stdOrd (Fin κ) t (l := s + 1) j (c + 1) (by omega)
  let q' : Fin (s + 1) := ⟨q.val, by omega⟩
  have hoq : o (.inl (.inr q')) = .inr q := standardOrderExtendedBasis_apply_low_block _ _ _ _ _ q
  let w : Ix (Fin κ ⊕ Fin (s + 1)) t j → k := fun b =>
    Sum.elim (fun s' => (((S.ϖ ^ (q.val + 1))⁻¹ : kˣ) : k) * v s') 0 (o' b)
  let C : Matrix (XIx (Fin κ) t (j + 1) ⊕ Fin c) (XIx (Fin κ) t j ⊕ Fin (c + 1)) k →
      Matrix (Ix (Fin κ ⊕ Fin (s + 1)) t j ⊕ t) (Ix (Fin κ ⊕ Fin (s + 1)) t j) k := fun z =>
    ((typeFrame S.ϖ o).coords (typeFrame S.ϖ o') z).submatrix (ixSucc _ t j) id
  have hPhi : ∀ z, (S.T t).Phi j c H z = (S.P.iter t S.μ S.tame j).Phi t (S.μ (j + 1)) (C z) := fun z => rfl
  set x' := x + Matrix.of fun r s' => if r = Sum.inr q then Sum.elim v 0 s' else 0 with hx'
  have key : ∀ a b, C x' a b = C x a b + if a = .inl (.inl (.inr q')) then w b else 0 := by
    intro a b
    have hiff : o (ixSucc _ t j a) = .inr q ↔ a = .inl (.inl (.inr q')) := by
      rw [← hoq, o.apply_eq_iff_eq, ← (ixSucc (Fin κ ⊕ Fin (s + 1)) t j).apply_eq_iff_eq]; rfl
    simp only [C, submatrix_apply, coords_typeFrame, hx', Matrix.add_apply, Matrix.of_apply, id, mul_add, add_mul]
    congr 1
    by_cases ha : a = .inl (.inl (.inr q'))
    · rw [if_pos ha, if_pos (hiff.2 ha), hiff.2 ha]
      simp only [w]
      rcases o' b with y | y <;> simp
    · rw [if_neg ha, if_neg (hiff.not.2 ha), mul_zero, zero_mul]
  have e2 : (C x').toRows₂ = (C x).toRows₂ := by
    ext a b; simp [toRows₂, key]
  have e1 : (C x').toRows₁ = (C x).toRows₁ + vecMulVec (Pi.single (.inl (.inr q')) 1) w := by
    ext a b
    simp only [toRows₁, Matrix.of_apply, key, Matrix.add_apply, vecMulVec_apply, Pi.single_apply, Sum.inl.injEq,
      ite_mul, one_mul, zero_mul]
  rw [hPhi, hPhi]
  split_ifs with hv
  · unfold TypeDatum.Phi
    rw [e1, e2, extZ_add_row S t hP j q' hq w ?_ ?_ _ (S.tame _)]
    · intro b
      simp only [w]
      rcases o' b with y | y
      · exact hv y
      · exact zero_mem _
    · intro l hl
      have hl' : l.val ≤ q.val + 1 := hl
      have : o' (.inl (.inr l)) = .inr ⟨l.val, by omega⟩ := standardOrderExtendedBasis_apply_low_block (Fin κ) t j (c + 1) _ ⟨l.val, by omega⟩
      simp only [w, this]; rfl
  · by_contra hne
    refine hv fun y => ?_
    have := TypeDatum.intM_of_Phi_ne_zero _ _ hne (.inl (.inl (.inr q'))) (o'.symm (.inl y))
    rw [key, if_pos rfl] at this
    have h0 : C x (.inl (.inl (.inr q'))) (o'.symm (.inl y)) = 0 := by
      change (typeFrame S.ϖ o).coords (typeFrame S.ϖ o') x (.inl (.inr q')) (o'.symm (.inl y)) = 0
      rw [coords_typeFrame, hoq, o'.apply_symm_apply, hx, mul_zero, zero_mul]
    rw [h0, zero_add] at this
    simp only [w, o'.apply_symm_apply, Sum.elim_inl] at this
    exact this
end GlobalTheory.SymChain.RowShift
