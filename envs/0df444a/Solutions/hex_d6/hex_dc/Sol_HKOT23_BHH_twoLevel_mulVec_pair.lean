-- Prove2me | solution 1 for HKOT23.BHH.twoLevel_mulVec_pair
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:13.778436+00:00
-- url     : https://prove2.me/submissions/6bcca91b-1fcc-41d7-94fb-33778616d202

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
theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (e : Bool ↪ α) (U : Matrix Bool Bool ℂ) (W : Matrix α α ℂ)
    (hpair : ∀ t u,W (e t) (e u)=U t u)
    (hoff : ∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e → W x y=(1:Matrix α α ℂ) x y)
    (v : α → ℂ) (t : Bool) :
    (W*ᵥv) (e t)=(U*ᵥ(v ∘ e)) t := by
  classical
  have hrange (k : α) : k ∈ Set.range e ↔ k=e false ∨ k=e true := by
    constructor
    · rintro ⟨b,rfl⟩; cases b <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_,rfl⟩
  change (∑ k : α,W (e t) k*v k)=_
  calc
    _ = ∑ k ∈ ({e false,e true}:Finset α),W (e t) k*v k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hk' : k ∉ Set.range e := by simpa only [hrange,Finset.mem_insert,
        Finset.mem_singleton] using hk
      rw [hoff _ _ (Or.inr hk'),Matrix.one_apply_ne]
      · exact zero_mul _
      · intro he; exact hk' (he ▸ ⟨t,rfl⟩)
    _ = (U*ᵥ(v ∘ e)) t := by
      rw [Finset.sum_pair (e.injective.ne Bool.false_ne_true)]
      simp [Matrix.mulVec,dotProduct,Fintype.sum_bool,hpair,Function.comp_def,add_comm]
