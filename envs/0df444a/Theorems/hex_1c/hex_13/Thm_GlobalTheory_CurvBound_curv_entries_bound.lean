-- Prove2me | Theorems.hex_1c.hex_13.Thm_GlobalTheory_CurvBound_curv_entries_bound
-- name    : GlobalTheory.CurvBound.curv_entries_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:52:09.093113+00:00
-- url     : https://prove2.me/theorems/1c13d29b-6ea1-555f-85bd-e888a951b62e
-- title:
--   Curv Bound: curv entries bound
-- statement:
--   The Curv Bound construction uses the curv entries bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureCompactBound.lean#L47-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureCompactBound.lean#L47-L90

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_7c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvBound
open GlobalTheory.HermFrame ComplexConjugate
variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.CurvBound.curv_entries_bound : ∀ (e n : ℕ) (U K : Set (Fin e → ℂ))
    (H₀ : (Fin e → ℂ) → Matrix (Fin n) (Fin n) ℂ), GlobalTheory.HermFrame.IsPosFrame U H₀ → IsCompact K →
    K ⊆ U → ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ ξ η : Fin e → ℂ,
      ∑ a, ∑ b, ‖GlobalTheory.HermFrame.curv H₀ z ξ η a b‖ ≤ B * ‖ξ‖ * ‖η‖ := by sorry
