-- Prove2me | solution 1 for QuantumInfo.Channel.apply_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T23:47:39.130506+00:00
-- url     : https://prove2.me/submissions/4f04bd01-3989-4d62-b602-8ea4a2883eca

module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_51.hex_58.Def_KnillLaflammeLean_QuantumInfo_Channel

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open QuantumInfo
open QuantumInfo.Channel
variable {n m ι : Type*} [Fintype n] [Fintype m] [Fintype ι] [DecidableEq n]
namespace QuantumInfo.Channel
theorem _root_.solution (Φ : Channel n m ι) (ρ σ : Matrix n n ℂ) :
    Φ.apply (ρ - σ) = Φ.apply ρ - Φ.apply σ := by
  simp only [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
end QuantumInfo.Channel
