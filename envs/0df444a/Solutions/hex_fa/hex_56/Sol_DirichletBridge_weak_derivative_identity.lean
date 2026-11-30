-- Prove2me | solution 1 for DirichletBridge.weak_derivative_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:57.141426+00:00
-- url     : https://prove2.me/submissions/b9a97a37-d353-44b1-9d0b-627082751906

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6c.hex_86.Thm_DirichletBridge_weakTestFunctional_H01

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (i : Fin 2)
    (φ : SmoothCore Set.univ) (u : H01 Ω) :
    ⟪coreValue Set.univ φ, gradient Ω i u⟫_ℝ +
      ⟪coreDeriv Set.univ (direction i) φ, value Ω u⟫_ℝ = 0 :=
  weakTestFunctional_H01 Ω i φ u
end DirichletBridge
