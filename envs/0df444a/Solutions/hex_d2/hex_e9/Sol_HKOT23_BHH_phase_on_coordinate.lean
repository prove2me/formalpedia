-- Prove2me | solution 1 for HKOT23.BHH.phase_on_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:54.19949+00:00
-- url     : https://prove2.me/submissions/6147a04b-f223-4c40-99c3-aed6a56425d2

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i : α) (c : ℂ) (hc : c*star c=1) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      W.val=Matrix.diagonal (fun k => if k=i then c else 1) := by
  classical
  obtain ⟨j,hji⟩ := exists_ne i
  let e := HKOT23.BHH.twoPointEmbedding i j hji.symm
  let D : Matrix Bool Bool ℂ := Matrix.diagonal (fun b => if b then 1 else c)
  have hD : D ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    have he : (fun b : Bool => (if b then (1:ℂ) else c)*star (if b then 1 else c))=
        (fun _ => 1) := by
      funext b
      cases b
      · exact hc
      · simp
    change Matrix.diagonal (fun b : Bool => (if b then (1:ℂ) else c)*star (if b then 1 else c))=1
    rw [he,Matrix.diagonal_one]
  obtain ⟨W,hW,hpair,hoff⟩ := hK e ⟨D,hD⟩
  refine ⟨W,hW,?_⟩
  ext x y
  by_cases hx : x ∈ Set.range e
  · by_cases hy : y ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hx
      obtain ⟨u,rfl⟩ := hy
      rw [hpair]
      cases t <;> cases u <;>
        simp [D,e,HKOT23.BHH.twoPointEmbedding,Matrix.diagonal_apply,hji,hji.symm]
    · have hyi : y ≠ i := by intro he; subst y; exact hy ⟨false,rfl⟩
      rw [hoff x y (Or.inr hy)]
      by_cases hxy : x=y
      · subst y; simp [Matrix.diagonal_apply,Matrix.one_apply,hyi]
      · simp [Matrix.diagonal_apply,Matrix.one_apply,hxy]
  · have hxi : x ≠ i := by intro he; subst x; exact hx ⟨false,rfl⟩
    rw [hoff x y (Or.inl hx)]
    simp [Matrix.diagonal_apply,Matrix.one_apply,hxi]
