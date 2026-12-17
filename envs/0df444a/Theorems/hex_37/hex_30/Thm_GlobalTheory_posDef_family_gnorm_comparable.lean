-- Prove2me | Theorems.hex_37.hex_30.Thm_GlobalTheory_posDef_family_gnorm_comparable
-- name    : GlobalTheory.posDef_family_gnorm_comparable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:55.338491+00:00
-- url     : https://prove2.me/theorems/3730e244-8ddc-5725-b350-762e975503c3
-- title:
--   Global Theory: pos Def family gnorm comparable
-- statement:
--   The Global Theory construction uses the pos Def family gnorm comparable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDefContinuousCompactNormEquiv.lean#L9-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDefContinuousCompactNormEquiv.lean#L9-L63

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_ab.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefContinuousCompactNormEquiv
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
open GlobalTheory

theorem GlobalTheory.posDef_family_gnorm_comparable : ∀ (e n : ℕ) (K : Set (Fin e → ℂ)) (H₀ : (Fin e → ℂ) → Matrix (Fin n) (Fin n) ℂ), IsCompact K → ContinuousOn H₀ K → (∀ z ∈ K, (H₀ z).PosDef) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ K, ∀ v : Fin n → ℂ, c * ‖v‖ ≤ GlobalTheory.HermFrame.gnorm (H₀ z) v ∧ GlobalTheory.HermFrame.gnorm (H₀ z) v ≤ C * ‖v‖ := by sorry
