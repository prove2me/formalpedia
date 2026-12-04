-- Prove2me | Theorems.hex_22.hex_fd.Thm_GlobalTheory_T_minor_two_by_two_triangular_product
-- name    : GlobalTheory.T.minor_two_by_two_triangular_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:08:33.359717+00:00
-- url     : https://prove2.me/theorems/22fdbdef-7377-5858-8cac-bb207d9c9ed8
-- title:
--   T: minor two by two triangular product
-- statement:
--   The T construction uses the minor two by two triangular product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorTwoByTwoTriangularProductStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorTwoByTwoTriangularProductStatement.lean#L9-L10

import Mathlib
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProduct
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_e0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minor_two_by_two_triangular_product : ∀ (ι : Type) (m : ι → ℕ) (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ (K : Type) [Field K] (S T C : Mat m K), Par m ⊤ S → Par m ⊤ T → AlmostLow τ a b C → AlmostLow τ a b (S * C * T) ∧ (∀ x : Root m, x ≠ ⟨τ, a⟩ → x ≠ ⟨τ, b⟩ → (S * C * T) x.1 x.2 x.2 = S x.1 x.2 x.2 * C x.1 x.2 x.2 * T x.1 x.2 x.2) ∧ (S * C * T) τ a b = S τ a a * C τ a b * T τ b b ∧ minor τ a b (S * C * T) = S τ a a * S τ b b * minor τ a b C * (T τ a a * T τ b b) := by sorry
