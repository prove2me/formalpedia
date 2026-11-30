-- Prove2me | Theorems.hex_42.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_T0_orthogonalProjector_mul_embeddingColumns
-- name    : ReciprocityTheory.ChartRestriction.G.T0.orthogonalProjector_mul_embeddingColumns
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:03:12.885793+00:00
-- url     : https://prove2.me/theorems/425ee0cb-7a58-4359-9748-4cf213802c77
-- title:
--   T0: orthogonal Projector mul embedding Columns
-- statement:
--   The T0 construction uses the orthogonal Projector mul embedding Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/OrthogonalProjectorMulEmbeddingColumns.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/OrthogonalProjectorMulEmbeddingColumns.lean#L91-L96

import Definitions.hex_33.hex_a9.Def_ReciprocityTheory_SemistableReduction_LatSemiSt
import Definitions.hex_06.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OrthogonalProjectorMulEmbeddingColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder
variable {K : Type} [Field K] {r k : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.T0.orthogonalProjector_mul_embeddingColumns (σ : K →+* ℂ) {b : Fin k → Fin r → K} (hb : LinearIndependent K b) :
    hPm σ b * hBm σ b = 0 := by sorry
