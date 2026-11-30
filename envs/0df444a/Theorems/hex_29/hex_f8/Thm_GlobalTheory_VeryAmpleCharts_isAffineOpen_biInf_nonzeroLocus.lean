-- Prove2me | Theorems.hex_29.hex_f8.Thm_GlobalTheory_VeryAmpleCharts_isAffineOpen_biInf_nonzeroLocus
-- name    : GlobalTheory.VeryAmpleCharts.isAffineOpen_biInf_nonzeroLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:54.445593+00:00
-- url     : https://prove2.me/theorems/29f84bd2-eef8-4bd6-8f98-2809a314e8d8
-- title:
--   Very Ample Charts: is Affine Open bi Inf nonzero Locus
-- statement:
--   The Very Ample Charts construction uses the is Affine Open bi Inf nonzero Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/VeryAmpleCompactQuasiSeparatedAffineCharts.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/VeryAmpleCompactQuasiSeparatedAffineCharts.lean#L24-L32

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {Y : Scheme.{0}} {H : LB Y}

theorem GlobalTheory.VeryAmpleCharts.isAffineOpen_biInf_nonzeroLocus {κ : Type} (hH : H.IsLB) (s : κ → LB.Sec H)
    (ha : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (I : Finset κ) (hI : I.Nonempty) :
    IsAffineOpen (⨅ i ∈ I, nonzeroLocus (s i)) := by sorry
