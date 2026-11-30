-- Prove2me | solution 1 for Auto.aestronglyMeasurable_bigU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:41:49.390126+00:00
-- url     : https://prove2.me/submissions/249b243e-9475-4942-a5e8-f8427d4f0381

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_65.hex_54.Thm_Auto_aestronglyMeasurable_finsetSum


set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
    (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.AEStronglyMeasurable (fun x ↦ bigU f s x) μ :=
  aestronglyMeasurable_finsetSum _ fun i _ ↦
    aestronglyMeasurable_finsetSum _ fun j _ ↦
      (((hf i).aestronglyMeasurable).mul ((hf j).aestronglyMeasurable).star).const_mul _
end Auto
