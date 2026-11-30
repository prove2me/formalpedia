-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.exists_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:36.886751+00:00
-- url     : https://prove2.me/submissions/e066095c-bf65-4b0e-a1bf-b544e4f7aa9f

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_99.hex_1c.Thm_PositivityTheory_HtPt_Ci_cone_step
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {Ω K : Type} [Field Ω] [Field K] (y : (Σ k, J k) → Ω) (w : (Σ k, J k) → K)
    (c : (k : B) → J k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) (f : MRing J) :
    ∃ (N : ℕ) (g : MRing J),
      mConeMap y g = MvPolynomial.C (chartEval y c f) * mConeMap y (∏ l, MvPolynomial.X ⟨l, c l⟩) ^ N ∧
      mConeMap w g = MvPolynomial.C (chartEval w c f) * mConeMap w (∏ l, MvPolynomial.X ⟨l, c l⟩) ^ N := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨N, f', h1, h2⟩ := hf
    obtain ⟨M, g', h3, h4⟩ := hg
    refine ⟨N + M, f' * (∏ l, MvPolynomial.X ⟨l, c l⟩) ^ M + g' * (∏ l, MvPolynomial.X ⟨l, c l⟩) ^ N, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, h1, h3, map_add, map_add]; ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, h2, h4, map_add, map_add]; ring
  | mul_X f q hf =>
    obtain ⟨N, f', h1, h2⟩ := hf
    refine ⟨N + 1, f' * (MvPolynomial.X q * ∏ l ∈ Finset.univ.erase q.1, MvPolynomial.X ⟨l, c l⟩), ?_, ?_⟩
    · rw [map_mul, cone_step y c hy, h1, map_mul, map_mul, chartEval, MvPolynomial.aeval_X]; ring
    · rw [map_mul, cone_step w c hw, h2, map_mul, map_mul, chartEval, MvPolynomial.aeval_X]; ring
end PositivityTheory.HtPt.Ci
