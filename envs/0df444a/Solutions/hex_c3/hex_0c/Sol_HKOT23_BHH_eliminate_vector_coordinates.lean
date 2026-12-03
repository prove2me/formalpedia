-- Prove2me | solution 1 for HKOT23.BHH.eliminate_vector_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:47.165761+00:00
-- url     : https://prove2.me/submissions/8b54066f-3691-48b1-8f49-778633b81395

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_75.hex_d7.Thm_HKOT23_BHH_eliminate_one_coordinate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i : α) (s : Finset α) (hi : i ∉ s) (v : α → ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      (∀ j ∈ s,(W.val*ᵥv) j=0) ∧
      (∀ k,k ∉ insert i s → W.val*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨1,K.one_mem,by simp,?_⟩
    intro k _
    exact Matrix.one_mulVec _
  | @insert j s hj ih =>
    have hij : i ≠ j := by intro he; subst j; exact hi (Finset.mem_insert_self _ _)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    obtain ⟨V,hV,hzero,hfix⟩ := ih his v
    obtain ⟨W,hW,hjzero,hoff,hWfix⟩ := HKOT23.BHH.eliminate_one_coordinate K hK i j hij (V.val*ᵥv)
    refine ⟨W*V,K.mul_mem hW hV,?_,?_⟩
    · intro k hk
      change ((W.val*V.val)*ᵥv) k=0
      rw [← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hjzero
      · rw [hoff _ k (by intro he; subst k; exact his hk)
          (by intro he; subst k; exact hj hk),hzero k hk]
    · intro k hk
      have hki : k ≠ i := by simp only [Finset.mem_insert,not_or] at hk; exact hk.1
      have hkj : k ≠ j := by simp only [Finset.mem_insert,not_or] at hk; exact hk.2.1
      have hks : k ∉ insert i s := by simp only [Finset.mem_insert,not_or] at hk ⊢; exact ⟨hk.1,hk.2.2⟩
      change (W.val*V.val)*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1
      rw [← Matrix.mulVec_mulVec,hfix k hks,hWfix k hki hkj]
