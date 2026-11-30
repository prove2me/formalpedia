-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_eq_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:18.619476+00:00
-- url     : https://prove2.me/submissions/b404e8df-74d5-4f16-8353-759168798c28

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    spectralDirichletEigenvalue Ω hbdd j =
      (PolyaBridge.CompactSpectral.spectralEigenvalue (dirichletResolventZero Ω hbdd) j)⁻¹ := by
  simp only [spectralDirichletEigenvalue, if_neg (by omega : j ≠ 0)]
end DirichletBridge
