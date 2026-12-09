-- Prove2me | solution 1 for HKOT23.FiniteSampler.uniform_controlled_synthesis_for_finite_entries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:53:54.719067+00:00
-- url     : https://prove2.me/submissions/ed0f84e4-2e5e-42ad-b6c8-8e9757c443ca

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_e3.hex_ee.Thm_HKOT23_FiniteSampler_uniform_synthesis_for_finite_entries

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix Thm49Primitives

private def lastFlag (q : ℕ) : Qubits (q+1) ≃ Bool × Qubits q where
  toFun x := (x (Fin.last q), fun i => x i.castSucc)
  invFun x := Fin.lastCases x.1 x.2
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  right_inv x := by
    apply Prod.ext
    · simp
    · funext i
      simp

open Classical in
theorem solution (q : ℕ) (F : Finset ℂ) :
    ∃ K : ℕ, ∀ U : Matrix.unitaryGroup (Qubits q) ℂ, (∀ i j, U.val i j ∈ F) →
      ∃ C : Circuit gates12 (q+1), C.size ≤ K ∧
        ∀ x y, C.unitary x y =
          if x (Fin.last q) = y (Fin.last q) then
            if x (Fin.last q) then U.val (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
            else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
          else 0 := by
  classical
  obtain ⟨K,hK⟩ := HKOT23.FiniteSampler.uniform_synthesis_for_finite_entries (q+1) (by omega)
    (insert 0 (insert 1 F))
  refine ⟨K,?_⟩
  intro U hU
  let e := (lastFlag q).symm
  let W := Matrix.reindexRingEquiv ℂ e (controlled U.val)
  have hW : W ∈ Matrix.unitaryGroup (Qubits (q+1)) ℂ := by
    let T := Matrix.reindexRingEquiv ℂ e
    have hu := Matrix.mem_unitaryGroup_iff.mp (controlled_mem_unitaryGroup U.property)
    change controlled U.val * (controlled U.val)ᴴ = 1 at hu
    have H : (T (controlled U.val))ᴴ = T ((controlled U.val)ᴴ) := by ext i j; rfl
    rw [Matrix.mem_unitaryGroup_iff]
    change T (controlled U.val) * (T (controlled U.val))ᴴ = 1
    rw [H,← map_mul,hu,map_one]
  have hEq (x y : Qubits (q+1)) : W x y =
      if x (Fin.last q) = y (Fin.last q) then
        if x (Fin.last q) then U.val (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      else 0 := rfl
  have hvals : ∀ i j, W i j ∈ insert 0 (insert 1 F) := by
    intro i j
    rw [hEq,Matrix.one_apply]
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hU _ _))
    · simp
    · simp
    · simp
  obtain ⟨C,hC,hSize⟩ := hK ⟨W,hW⟩ hvals
  exact ⟨C,hSize,fun x y => (congrArg (fun M => M x y) hC).trans (hEq x y)⟩
