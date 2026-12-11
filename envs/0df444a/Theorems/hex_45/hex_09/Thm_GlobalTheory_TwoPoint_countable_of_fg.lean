-- Prove2me | Theorems.hex_45.hex_09.Thm_GlobalTheory_TwoPoint_countable_of_fg
-- name    : GlobalTheory.TwoPoint.countable_of_fg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:35:11.415427+00:00
-- url     : https://prove2.me/theorems/450923f3-6761-52bc-9caa-4b4910bb6395
-- title:
--   Two Point: countable of fg
-- statement:
--   The Two Point construction uses the countable of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatesOnSmoothOfPair.lean#L279-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatesOnSmoothOfPair.lean#L279-L285

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_27.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSmoothProjectiveVarietyProperties
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleModuloEffectiveAwayFromPointPullAffine
import Definitions.hex_78.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleBaseChangeFieldExtension
import Definitions.hex_67.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundleOfSmulClassEqAmpleAtAddNef
import Definitions.hex_f3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeIntersectionNumberSubvarietyThroughPositive
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNefBigOfClassEqSmulAddSmul
import Definitions.hex_67.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMulIntersectionLeOfNefClassOnClosed
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSectionsFiniteSpan
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOverFieldEqOfClosedPointImageEq
import Definitions.hex_ef.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImageSectionProjectiveOverField
import Definitions.hex_61.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleValueAtPointNeZeroIffMemNonzeroLocus
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingsAgreeOnSubfieldNe
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_1a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatesOnSmoothOfPair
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TwoPoint

theorem GlobalTheory.TwoPoint.countable_of_fg (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Countable K]
    (h : (⊤ : IntermediateField K Ω).FG) : Countable Ω := by sorry
