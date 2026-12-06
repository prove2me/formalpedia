-- Prove2me | Theorems.hex_32.hex_2a.Thm_GlobalTheory_HilbertSamuel_Model_exists_data_of_positivity
-- name    : GlobalTheory.HilbertSamuel.Model.exists_data_of_positivity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:32.745478+00:00
-- url     : https://prove2.me/theorems/322a5063-db7f-5341-9c6a-9c91a4dbd85e
-- title:
--   Model: exists data of positivity
-- statement:
--   The Model construction uses the exists data of positivity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDataOfPositivity.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDataOfPositivity.lean#L158-L167

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
include hT

theorem GlobalTheory.HilbertSamuel.Model.exists_data_of_positivity (h : G.Positivity) :
    ∃ X : Data F, X.D = G.D ∧ X.T = T ∧ X.d = Module.finrank F (G.global T) ∧ X.del = G.del ∧ X.Positivity ∧
      X.MulStable ∧ X.MulBound (fun _ => X.beta) ∧ X.ShortGenerators ∧ X.ShortFamily X.D X.LamD ∧
      X.ShortFamily X.T X.LamT := by sorry
