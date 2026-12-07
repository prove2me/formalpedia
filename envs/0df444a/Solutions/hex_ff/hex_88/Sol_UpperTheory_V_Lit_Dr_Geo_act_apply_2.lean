-- Prove2me | solution 2 for UpperTheory.V.Lit.Dr.Geo.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:43.248729+00:00
-- url     : https://prove2.me/submissions/c6831205-62ad-41e3-a229-3587862f41b3

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)
theorem solution (q : ℕ) (γ : Γ) (w : G.Om q) (s : S) (p : V) (v : Fin q → V) :
    (G.act q γ w).1 s p v = G.ξ γ *ᵥ w.1 (G.σ γ⁻¹ s) (G.ρ γ⁻¹ p) (fun i => G.ρ γ⁻¹ (v i)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
