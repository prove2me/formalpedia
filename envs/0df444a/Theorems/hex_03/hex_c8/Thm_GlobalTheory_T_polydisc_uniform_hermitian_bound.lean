-- Prove2me | Theorems.hex_03.hex_c8.Thm_GlobalTheory_T_polydisc_uniform_hermitian_bound
-- name    : GlobalTheory.T.polydisc_uniform_hermitian_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:22.090634+00:00
-- url     : https://prove2.me/theorems/03c8c704-bc58-56db-b366-9815028a063f
-- title:
--   T: polydisc uniform hermitian bound
-- statement:
--   The T construction uses the polydisc uniform hermitian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBoundStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBoundStatement.lean#L12-L13

import Mathlib
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBoundStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polydisc_uniform_hermitian_bound : ∀ (n a g rk : ℕ) (ha : a ≤ n) (τ₀ : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (d : ℝ) (Dn : ℕ), GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.IsPeriodChart rk τ₀ B → 0 < d → 0 < Dn → ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ C ∧ ∀ z₀ ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.polydisc n ρ, ∀ (Λ : Set (Fin g → ℂ)) (g' : ℕ) (π : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (H' : Matrix (Fin g') (Fin g') ℂ), H'.IsHermitian → (∀ w : Fin g' → ℂ, w ≠ 0 → 0 < (hermForm H' w w).re) → Submodule.span ℝ (π '' Λ) = ⊤ → Module.finrank ℝ (Submodule.span ℝ Λ) + Module.finrank ℂ (LinearMap.ker π) ≤ 2 * g → (∀ v ∈ Λ, ∀ w ∈ Λ, ∃ ζ ζ' : (Fin n → ℂ) → Fin g → ℂ, ContinuousAt ζ z₀ ∧ ContinuousAt ζ' z₀ ∧ ζ z₀ = v ∧ ζ' z₀ = w ∧ ∀ᶠ z in 𝓝 z₀, (∀ i : Fin a, z (Fin.castLE ha i) ≠ 0) → (hermForm (((d : ℝ) : ℂ) • (GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.hodgeGram ha τ₀ B z)⁻¹) (ζ z) (ζ' z)).im = (hermForm H' (π v) (π w)).im) → (∃ large₂ : Fin a → ℂ, (∀ i, z₀ (Fin.castLE ha i) ≠ 0 → Complex.exp (large₂ i) = z₀ (Fin.castLE ha i)) ∧ ∀ m m' : Fin g → ℤ, (∀ i, z₀ (Fin.castLE ha i) = 0 → B i *ᵥ m' = 0) → (Dn : ℂ) • ((fun i => (m i : ℂ)) + GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.period τ₀ B z₀ large₂ *ᵥ fun i => (m' i : ℂ)) ∈ Λ) → ∀ v : Fin g → ℂ, (hermForm H' (π v) (π v)).re ≤ C * ‖v‖ ^ 2 := by sorry
