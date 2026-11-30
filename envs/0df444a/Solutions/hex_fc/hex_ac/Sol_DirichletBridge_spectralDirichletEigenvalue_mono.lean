-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:08.097329+00:00
-- url     : https://prove2.me/submissions/76da51fd-4018-4663-8b65-79e808640d5d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_80.hex_11.Thm_DirichletBridge_variationalEigenvalue_mono
public import Theorems.hex_07.hex_53.Thm_DirichletBridge_variationalEigenvalue_eq_spectral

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
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    Monotone (spectralDirichletEigenvalue Ω hbdd) := by
  have heq := funext (variationalEigenvalue_eq_spectral Ω hopen hne hbdd)
  rw [← heq]
  exact variationalEigenvalue_mono hopen hne
end DirichletBridge
