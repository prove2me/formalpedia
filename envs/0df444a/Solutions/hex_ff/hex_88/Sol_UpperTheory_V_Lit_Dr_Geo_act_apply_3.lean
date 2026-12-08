-- Prove2me | solution 3 for UpperTheory.V.Lit.Dr.Geo.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:20.859292+00:00
-- url     : https://prove2.me/submissions/63f9fef6-1c03-4bf7-a437-0617c5959c0c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold G.act; first | rfl | simp_all | ring | omega | grind | aesop)
