-- Prove2me | Theorems.hex_3d.hex_92.Thm_GlobalTheory_GenLimit_exists_forall_of_cofiltered
-- name    : GlobalTheory.GenLimit.exists_forall_of_cofiltered
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:31:07.028604+00:00
-- url     : https://prove2.me/theorems/3d922df7-280a-5eec-a498-613579d436fd
-- title:
--   Gen Limit: exists forall of cofiltered
-- statement:
--   The Gen Limit construction uses the exists forall of cofiltered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L47-L59

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit

theorem GlobalTheory.GenLimit.exists_forall_of_cofiltered {I : Type} [Category.{0} I] [IsCofiltered I] {i : I} {J : Type}
    [Finite J] (P : J → ∀ j : I, (j ⟶ i) → Prop)
    (mono : ∀ k j j' (g : j' ⟶ j) (f : j ⟶ i), P k j f → P k j' (g ≫ f))
    (ex : ∀ k, ∃ j f, P k j f) : ∃ j f, ∀ k, P k j f := by sorry
