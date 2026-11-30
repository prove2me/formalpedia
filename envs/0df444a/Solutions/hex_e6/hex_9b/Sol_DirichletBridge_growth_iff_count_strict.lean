-- Prove2me | solution 1 for DirichletBridge.growth_iff_count_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:10.796244+00:00
-- url     : https://prove2.me/submissions/6ab1cad8-8bdc-410c-adbf-f158c0270db5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2f.hex_67.Thm_DirichletBridge_count_strict_of_growth
public import Theorems.hex_2e.hex_61.Thm_DirichletBridge_growth_of_count_strict

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (eig : ℕ → ℝ) (hmono : Monotone eig)
    (hpos : ∀ j, 1 ≤ j → 0 < eig j)
    (hfin : ∀ E, (countingSet eig E).Finite)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ j, 1 ≤ j → c * j < a * eig j) ↔
      (∀ E, 0 < E → c * count eig E < a * E) := by
  constructor
  · intro hbound E hE
    exact count_strict_of_growth eig hmono ha hc hbound hE
  · exact growth_of_count_strict eig hmono hpos hfin hc
end DirichletBridge
