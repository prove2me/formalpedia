-- Prove2me | Theorems.hex_1d.hex_cb.Thm_GlobalTheory_Vert_Model_Hom_exists_finite_free_off_codim_two
-- name    : GlobalTheory.Vert.Model.Hom.exists_finite_free_off_codim_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:11.838404+00:00
-- url     : https://prove2.me/theorems/1dcbd0a0-0bf3-5bf5-8b35-c9a29d56ff01
-- title:
--   Hom: exists finite free off codim two
-- statement:
--   The Hom construction uses the exists finite free off codim two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatLocusCodimBound.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatLocusCodimBound.lean#L16-L31

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_73.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegreeStatement
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZeroStatement
import Definitions.hex_a1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRefineStatement
import Definitions.hex_f2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeRankGenericFibreStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBoundStatement
import Definitions.hex_a9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocusCodimBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom

theorem GlobalTheory.Vert.Model.Hom.exists_finite_free_off_codim_two : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B.X → f.relDim = 0 → ∃ (U : B.X.Opens) (n : ℕ), 0 < n ∧ f.fibreDeg 1 = n ∧ topologicalKrullDim ((U : Set B.X)ᶜ : Set B.X) + 1 ≤ (B.relDim : WithBot ℕ∞) ∧ ∀ x ∈ U, ∃ V : B.X.Opens, x ∈ V ∧ V ≤ U ∧ IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧ (letI := (f.f.app V).hom.toAlgebra; Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = n) := by sorry
