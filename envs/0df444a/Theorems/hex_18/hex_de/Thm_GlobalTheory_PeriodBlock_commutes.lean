-- Prove2me | Theorems.hex_18.hex_de.Thm_GlobalTheory_PeriodBlock_commutes
-- name    : GlobalTheory.PeriodBlock.commutes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:50:24.328873+00:00
-- url     : https://prove2.me/theorems/18decdac-caba-53d6-9b82-cd5bd611111d
-- title:
--   Period Block: commutes
-- statement:
--   The Period Block construction uses the commutes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodTransformationUnitary.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodTransformationUnitary.lean#L44-L59

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
noncomputable section
open GlobalTheory GlobalTheory.PeriodBlock
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {H : Host E} {Dd : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}

theorem GlobalTheory.PeriodBlock.commutes {P P' : Dd.La →+ (Fin g → ℂ)} (hP : IsPeriod Dd ty P) (hP' : IsPeriod Dd ty P')
    (gam : Dd.La ≃ₗ[𝓞 E] Dd.La) (h : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (e : ∀ x, P' (gam x) = h (P x))
    (a : 𝓞 E) (z : Fin g → ℂ) : h (fun i => ty i (a : E) * z i) = fun i => ty i (a : E) * h z i := by sorry
