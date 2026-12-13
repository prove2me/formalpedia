-- Prove2me | solution 2 for Auto.triangularHilbertLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.471598+00:00
-- url     : https://prove2.me/submissions/3f931343-06bb-4343-85aa-99bc4f60a8c0

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
public section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology Real
public section
open Auto
open MeasureTheory Filter Topology Matrix Real
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
theorem solution (F₀ F₁ F₂ : SchwartzMap (ℝ × ℝ) ℂ) :
    triangularHilbertLinear F₀ F₁ F₂ = triangularHilbert F₀ F₁ F₂ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold triangularHilbertLinear; try unfold triangularHilbert; first | rfl | simp_all | ring | omega | grind | aesop)
