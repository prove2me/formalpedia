-- Prove2me | solution 1 for P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:55:32.256267+00:00
-- url     : https://prove2.me/submissions/de833d1b-b3f2-4187-869c-eda63cb5642f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {V : Type*} [AddCommGroup V] {A B C D : Set V}
    (h : Disjoint (A - B) (C - D)) : Disjoint (A + D) (C + B) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, d, hd, hx'⟩ := Set.mem_add.mp hx
  obtain ⟨c, hc, b, hb, hy'⟩ := Set.mem_add.mp hy
  have h2 : a + d = c + b := hx'.trans hy'.symm
  have hkey : c - d = a - b := by
    have hz : a - b - (c - d) = (a + d) - (c + b) := by abel
    have hzero : a - b - (c - d) = 0 := by rw [hz, h2, sub_self]
    exact (sub_eq_zero.mp hzero).symm
  exact Set.disjoint_left.mp h (Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩)
    (Set.mem_sub.mpr ⟨c, hc, d, hd, hkey⟩)
end Auto
