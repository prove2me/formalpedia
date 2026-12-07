-- Prove2me | solution 2 for QuantumInfo.encoderKL_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:04.103574+00:00
-- url     : https://prove2.me/submissions/e9a99bd1-f840-4dcb-bd9c-d8d665037ca5

module
public import Definitions.hex_51.hex_58.Def_KnillLaflammeLean_QuantumInfo_Channel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Definitions.hex_de.hex_bb.Def_KnillLaflammeLean_QuantumInfo_KnillLaflamme
set_option autoImplicit false
@[expose] public section
public section
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate
open QuantumInfo
variable {n : Type*} [Fintype n]
variable [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Matrix n n ℂ} {E : ι → Matrix n n ℂ} {c : Matrix ι ι ℂ}
variable {L : Type*} [Fintype L] [DecidableEq L] {V : Matrix n L ℂ}
omit [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype L]
theorem solution {E : ι → Matrix n n ℂ} :
    EncoderKL V E ↔ ∀ i j, ∃ γ : ℂ, Vᴴ * (E i)ᴴ * E j * V = γ • 1 := by 
  first | exact Iff.rfl | rfl | simp
