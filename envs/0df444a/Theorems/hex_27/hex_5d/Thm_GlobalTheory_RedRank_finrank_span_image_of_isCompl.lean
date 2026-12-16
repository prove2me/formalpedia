-- Prove2me | Theorems.hex_27.hex_5d.Thm_GlobalTheory_RedRank_finrank_span_image_of_isCompl
-- name    : GlobalTheory.RedRank.finrank_span_image_of_isCompl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:07.022988+00:00
-- url     : https://prove2.me/theorems/275d62f2-95f8-5f78-b3d4-f732e0f985f4
-- title:
--   Red Rank: finrank span image of is Compl
-- statement:
--   The Red Rank construction uses the finrank span image of is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImageOfIsCompl.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImageOfIsCompl.lean#L17-L43

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetCondTensorDefinite
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImageOfIsCompl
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame GlobalTheory.FlagPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.RedRank

theorem GlobalTheory.RedRank.finrank_span_image_of_isCompl {R S M M' : Type*} [CommRing R] [Nontrivial R] [Field S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    {g : M →ₗ[R] M'} (hb : IsBaseChange S g) {P Q : Submodule R M} (hPQ : IsCompl P Q)
    [Module.Free R P] [Module.Finite R P] :
    Module.finrank S (Submodule.span S (g '' P)) = Module.finrank R P := by sorry
