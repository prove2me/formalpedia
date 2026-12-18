-- Prove2me | Theorems.hex_0f.hex_30.Thm_UpperTheory_comparison_of_line_bundle_sections
-- name    : UpperTheory.comparison_of_line_bundle_sections
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:57:33.034478+00:00
-- url     : https://prove2.me/theorems/0f30a822-25c2-5ecb-8523-9a517834173c
-- title:
--   Upper Theory: comparison of line bundle sections
-- statement:
--   The Upper Theory construction uses the comparison of line bundle sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ComparisonOfLineBundleSections.lean#L103-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ComparisonOfLineBundleSections.lean#L103-L160

import Mathlib
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
import Definitions.hex_d3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatementStatement
import Definitions.hex_ea.hex_68.Def_Development_AutomorphicArithmetic_DivisorFrames_ComparisonOfLineBundleSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.CovCmp
open scoped Classical
open UpperTheory.SpecialPointValuations

theorem UpperTheory.comparison_of_line_bundle_sections :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V V₁ V₂ : Mean4O.Cover Y) (π₁ : V.X ⟶ V₁.X) (π₂ : V.X ⟶ V₂.X), Lies V V₁ π₁ → Lies V V₂ π₂ → ∀ (h₁ : π₁ (genericPoint V.X) ⤳ genericPoint V₁.X) (h₂ : π₂ (genericPoint V.X) ⤳ genericPoint V₂.X) (L₁ : LB V₁.X), L₁.IsLB → ∀ (s₁ : L₁.ι → V₁.X.functionFieldˣ) (L₂ : LB V₂.X), L₂.IsLB → ∀ (s₂ : L₂.ι → V₂.X.functionFieldˣ) (l : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) (m₁ m₂ : ℕ), (∀ v, CRead V₁ v L₁ s₁ fun e y => (m₁ : ℝ) * l v e y) → (∀ v, CRead V₂ v L₂ s₂ fun e y => (m₂ : ℝ) * l v e y) → ∀ (x : V.X) (i₁ : L₁.ι) (i₂ : L₂.ι), π₁ x ∈ L₁.U i₁ → π₂ x ∈ L₂.U i₂ → UnitAt x (SmallSec.fnMap π₁ h₁ (s₁ i₁ : V₁.X.functionField) ^ m₂ / SmallSec.fnMap π₂ h₂ (s₂ i₂ : V₂.X.functionField) ^ m₁) := by sorry
