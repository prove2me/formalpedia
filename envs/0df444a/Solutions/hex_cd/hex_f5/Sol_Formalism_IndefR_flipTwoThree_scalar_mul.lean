-- Prove2me | solution 1 for Formalism.IndefR.flipTwoThree.scalar_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:35.820169+00:00
-- url     : https://prove2.me/submissions/7ec052fd-e01a-402e-a17e-48d16f2b7682

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χ χ' : (AE D)ˣ →* Circle)
    (ω ω' : GA D V × GA D W →* Module.End ℂ (Hth ψ V W))
theorem _root_.solution (hΘ : ThetaNZ ψ V W) (c : GA D V × GA D W → ℂ) (hc : ∀ p, ω' p = c p • ω p)
    (p q : GA D V × GA D W) : c (p * q) = c p * c q  := by
  obtain ⟨Φ, hΦ⟩ := hΘ
  have hΦ0 : Φ ≠ 0 := fun h => hΦ (by rw [h]; rfl)
  have hne : ω (p * q) Φ ≠ 0 := by
    intro h
    apply hΦ0
    have := congrArg (ω (p * q)⁻¹) h
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
    exact this
  have h1 : c (p * q) • ω (p * q) Φ = (c p * c q) • ω (p * q) Φ := by
    have e : ω' (p * q) Φ = (ω' p * ω' q) Φ := by rw [map_mul]
    rw [hc, Module.End.mul_apply, hc p, hc q] at e
    simp only [LinearMap.smul_apply, map_smul] at e
    rw [e, smul_smul, map_mul, Module.End.mul_apply, mul_comm (c q)]
  have h2 : (c (p * q) - c p * c q) • ω (p * q) Φ = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)

