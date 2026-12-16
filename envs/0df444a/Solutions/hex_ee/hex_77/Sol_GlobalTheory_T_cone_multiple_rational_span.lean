-- Prove2me | solution 1 for GlobalTheory.T.cone_multiple_rational_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:33:07.553127+00:00
-- url     : https://prove2.me/submissions/8d68028c-77fc-4511-be9d-c2bf3a41d2ec

import Mathlib
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpan
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_0f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpanStatement
import Theorems.hex_fe.hex_b9.Thm_GlobalTheory_ChartMono_exists_intPiece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (k : ℕ) (δ : Fin k → LinearMap.BilinForm ℤ X) (N : ℕ) (S : Set (LinearMap.BilinForm ℤ X)), IsPolFanOn H.bar φ X → IsCone H.bar φ δ → (∀ β ∈ S, ∃ (M : ℕ) (a : Fin k → ℤ), 0 < M ∧ (M : ℤ) • β = ∑ i, a i • δ i) → ∀ be : LinearMap.BilinForm ℤ X, GlobalTheory.ChartMono.InRealCone δ be → ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, (ℓ be : ℝ) = N * φ.evalZ be ∧ ∀ β ∈ S, β ∈ balForms H.bar X → (∀ y, 0 ≤ β y y) → N * φ.evalZ β ≤ ℓ β := by
  first | exact @GlobalTheory.ChartMono.exists_intPiece | exact GlobalTheory.ChartMono.exists_intPiece | (intros; apply GlobalTheory.ChartMono.exists_intPiece <;> assumption)
end _root_.GlobalTheory.T
