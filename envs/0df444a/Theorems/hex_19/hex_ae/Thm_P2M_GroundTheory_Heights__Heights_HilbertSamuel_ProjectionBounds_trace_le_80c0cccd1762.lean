-- Prove2me | Theorems.hex_19.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_trace_le_80c0cccd1762
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_trace_le_80c0cccd1762
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:34.105144+00:00
-- url     : https://prove2.me/theorems/19ae6e76-9217-5d32-9fd2-eabbfdd6fbad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds trace le 80c0cccd1762: P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds trace le 80c0cccd1762
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds trace le 80c0cccd1762 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds trace le 80c0cccd1762 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjectionBounds.lean#L94-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjectionBounds.lean#L94-L126

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_trace_le_80c0cccd1762 {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) {N : ℕ}
    (f : MvPolynomial (Ix κ) ℤ) (g : MvPolynomial (Fin (D + 1)) ℤ) (hf : f.IsHomogeneous N)
    (hg : g.IsHomogeneous N) (htr : aeval (x ∘ e) g = secTrace x e N (aeval x f)) {S : ℝ}
    (hS : ∀ z ∈ pts (coordIdeal ℤ x), ‖eval z (map (Int.castRingHom ℂ) f)‖ ≤ S * pnorm e z ^ N)
    (w : Fin (D + 1) → ℂ) :
    ‖eval w (map (Int.castRingHom ℂ) g)‖ ≤ (projDeg x e : ℝ) * S * Real.sqrt (sqN w) ^ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjectionBounds».«trace_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_trace_le_80c0cccd1762
