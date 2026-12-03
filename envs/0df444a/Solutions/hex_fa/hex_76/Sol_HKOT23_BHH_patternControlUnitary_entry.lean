-- Prove2me | solution 1 for HKOT23.BHH.patternControlUnitary_entry
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:00.355749+00:00
-- url     : https://prove2.me/submissions/588a3286-fa73-4928-b978-a20fe9042e3c

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH







theorem basisPermutationHom_conjugate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (A : Matrix α α ℂ) :
    (basisPermutationHom σ).val*A*(basisPermutationHom σ⁻¹).val=
      A.submatrix σ.symm σ.symm := by
  change σ.symm.toPEquiv.toMatrix*A*σ.toPEquiv.toMatrix=_
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl











end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

















theorem multiControlUnitary_entry (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ)
    (x y : Qubits (n+1)) :
    (multiControlUnitary n U).val x y=
      if Fin.tail x=Fin.tail y then
        (if controlsTrue (Fin.tail x) then U.val (x 0) (y 0) else (1:Matrix Bool Bool ℂ) (x 0) (y 0))
      else 0 := by
  classical
  simp only [multiControlUnitary,Matrix.submatrix_apply,blockDiagonalMatrix,tailHeadEquiv,Equiv.coe_fn_mk]
  split_ifs <;> rfl

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem zero_not_mem_patternFlipSet {n : ℕ} (pat : Qubits n) :
    (0:Fin (n+1)) ∉ patternFlipSet pat := by
  simp [patternFlipSet]

theorem succ_mem_patternFlipSet {n : ℕ} (pat : Qubits n) (i : Fin n) :
    i.succ ∈ patternFlipSet pat ↔ pat i=false := by
  simp [patternFlipSet]



theorem patternFlip_involutive {n : ℕ} (pat : Qubits n) :
    Function.Involutive (patternFlip pat) := by
  intro r
  funext i
  cases h : pat i <;> simp [patternFlip,h]

theorem patternFlip_controlsTrue {n : ℕ} (pat r : Qubits n) :
    controlsTrue (patternFlip pat r)=decide (r=pat) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [controlsTrue,decide_eq_true_eq]
  rw [funext_iff]
  apply forall_congr'
  intro i
  cases hp : pat i <;> cases hr : r i <;> simp [patternFlip,hp,hr]

theorem flipSetEquiv_pattern_cons {n : ℕ} (pat r : Qubits n) (t : Bool) :
    flipSetEquiv (patternFlipSet pat) (Fin.cons t r)=Fin.cons t (patternFlip pat r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flipSetEquiv,zero_not_mem_patternFlipSet]
  · change (if j.succ ∈ patternFlipSet pat then !(r j) else r j)=
      (if pat j then r j else !(r j))
    simp only [succ_mem_patternFlipSet]
    cases pat j <;> simp









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {n : ℕ} (pat r s : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) (t u : Bool) :
    (HKOT23.BHH.patternControlUnitary pat U).val (Fin.cons t r) (Fin.cons u s)=
      if r=s then (if r=pat then U.val t u else (1:Matrix Bool Bool ℂ) t u) else 0 := by
  classical
  have hinj := (HKOT23.BHH.patternFlip_involutive pat).injective
  change ((HKOT23.BHH.basisPermutationHom (HKOT23.BHH.flipSetEquiv (HKOT23.BHH.patternFlipSet pat))).val*
    (HKOT23.BHH.multiControlUnitary n U).val*
    (HKOT23.BHH.basisPermutationHom ((HKOT23.BHH.flipSetEquiv (HKOT23.BHH.patternFlipSet pat))⁻¹)).val) _ _=_
  rw [HKOT23.BHH.basisPermutationHom_conjugate]
  change (HKOT23.BHH.multiControlUnitary n U).val
    (HKOT23.BHH.flipSetEquiv (HKOT23.BHH.patternFlipSet pat) (Fin.cons t r))
    (HKOT23.BHH.flipSetEquiv (HKOT23.BHH.patternFlipSet pat) (Fin.cons u s))=_
  rw [HKOT23.BHH.flipSetEquiv_pattern_cons,HKOT23.BHH.flipSetEquiv_pattern_cons,HKOT23.BHH.multiControlUnitary_entry]
  simp only [Fin.tail_cons,Fin.cons_zero,HKOT23.BHH.patternFlip_controlsTrue,hinj.eq_iff,
    decide_eq_true_eq]
  rfl
