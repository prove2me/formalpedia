-- Prove2me | Theorems.hex_1b.hex_6b.Thm_GlobalTheory_RedForm_bilin_skew_of_alt
-- name    : GlobalTheory.RedForm.bilin_skew_of_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:51:49.925533+00:00
-- url     : https://prove2.me/theorems/1b6ba632-781a-58ac-8315-fe75e4fc5ad0
-- title:
--   Red Form: bilin skew of alt
-- statement:
--   The Red Form construction uses the bilin skew of alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeAdjoint.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeAdjoint.lean#L9-L13

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedForm

theorem GlobalTheory.RedForm.bilin_skew_of_alt {M : Type} [AddCommGroup M] (B : LinearMap.BilinForm ℤ M) (halt : ∀ x, B x x = 0)
    (x y : M) : B x y = - B y x := by sorry
