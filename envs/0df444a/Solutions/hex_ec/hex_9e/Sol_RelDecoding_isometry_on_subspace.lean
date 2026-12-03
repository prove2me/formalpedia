-- Prove2me | solution 1 for RelDecoding.isometry_on_subspace
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:29.825866+00:00
-- url     : https://prove2.me/submissions/1b08e718-6950-4190-9415-017fabbb4009

import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace
import Definitions.hex_73.hex_e8.Def_RelDecoding_norm2

set_option autoImplicit false
open RelDecoding LIDT.MIPStarRE.Quantum
open scoped ComplexOrder

private theorem trace_faithful {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : normalizedTrace (star A * A) = 0) : A = 0 := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
      letI := hn
      exact Subsingleton.elim _ _
  | inr hn =>
      letI := hn
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (div_eq_zero_iff.mp hA).resolve_right hc

theorem solution {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB]
    [DecidableEq nB] {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (b : Fin s → Matrix nB nB ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) (hπ : ∀ i, π (gen a i) = b i)
    (V : Submodule ℂ (genAlg a))
    (hV : ∀ X ∈ V, ∀ Y ∈ V, normalizedTrace (star (π X) * π Y) =
      normalizedTrace (star (X : Matrix nA nA ℂ) * (Y : Matrix nA nA ℂ))) :
    (∀ X ∈ V, norm2 (π X) = norm2 (X : Matrix nA nA ℂ)) ∧ Set.InjOn π (V : Set (genAlg a)) := by
  constructor
  · intro X hX
    exact congrArg (fun z : ℂ => Real.sqrt z.re) (hV X hX X hX)
  · intro X hX Y hY hXY
    have hDiff : X - Y ∈ V := V.sub_mem hX hY
    have hπDiff : π (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
    have hτ := hV (X - Y) hDiff (X - Y) hDiff
    rw [hπDiff, star_zero, zero_mul, normalizedTrace_zero] at hτ
    have hmat : ((X - Y : genAlg a) : Matrix nA nA ℂ) = 0 :=
      trace_faithful _ hτ.symm
    apply sub_eq_zero.mp
    exact Subtype.ext hmat

#print axioms solution
