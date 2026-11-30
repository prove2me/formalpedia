-- Prove2me | solution 1 for DirichletBridge.strict_polya_spectral_counting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:44.374129+00:00
-- url     : https://prove2.me/submissions/6277a4c1-4889-4f3f-ac53-3d8ec9933622

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_05.hex_6f.Thm_DirichletBridge_strict_polya_counting
public import Theorems.hex_a3.hex_20.Thm_DirichletBridge_spectralCounting_eq_variationalCounting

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
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω)
    (E : ℝ) (hE : 0 < E) :
    (spectralDirichletCountingFunction Ω hbdd E : ℝ) < (volume Ω).toReal * E / (4 * π) := by
  letI : SimplyConnectedSpace Ω := hsc
  have hne : Ω.Nonempty := Set.nonempty_coe_sort.mp (inferInstance : Nonempty Ω)
  rw [spectralCounting_eq_variationalCounting Ω hopen hne hbdd E]
  exact strict_polya_counting Ω hopen hbdd hsc E hE
end DirichletBridge
