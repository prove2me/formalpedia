-- Prove2me | solution 1 for DirichletBridge.inclusion_coreToH01_coeFn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:35.450006+00:00
-- url     : https://prove2.me/submissions/4d81612c-37de-4766-8094-e8f1adac4aef

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_bc.hex_bd.Thm_DirichletBridge_inclusion_coeFn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : SmoothCore Ω) :
    (inclusion Ω (coreToH01 Ω u) : ℂ → ℝ) =ᵐ[volume.restrict Ω] (u : ℂ → ℝ) := by
  apply (inclusion_coeFn Ω (coreToH01 Ω u)).trans
  change ((core_memLp Ω u).toLp (u : ℂ → ℝ) : ℂ → ℝ) =ᵐ[volume.restrict Ω] _
  exact ae_restrict_of_ae (core_memLp Ω u).coeFn_toLp
end DirichletBridge
