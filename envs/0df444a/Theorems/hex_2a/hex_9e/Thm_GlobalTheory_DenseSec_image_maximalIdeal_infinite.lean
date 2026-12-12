-- Prove2me | Theorems.hex_2a.hex_9e.Thm_GlobalTheory_DenseSec_image_maximalIdeal_infinite
-- name    : GlobalTheory.DenseSec.image_maximalIdeal_infinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:57:20.930332+00:00
-- url     : https://prove2.me/theorems/2a9e0a83-a635-5249-ad54-902cd2a99d09
-- title:
--   Dense Sec: image maximal Ideal infinite
-- statement:
--   The Dense Sec construction uses the image maximal Ideal infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGroupSectionsDenseInFibres.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGroupSectionsDenseInFibres.lean#L22-L52

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_47.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtChart
import Definitions.hex_14.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleChartSmoothAlgebraLocalPointStatement
import Definitions.hex_b8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionLiftingResidueValuesStatement
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyVanishingOfFibreStatement
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhdStatement
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGroupSectionsDenseInFibres
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.DenseSec

theorem GlobalTheory.DenseSec.image_maximalIdeal_infinite {R Ω : Type} [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
    (hker : RingHom.ker (algebraMap R Ω) ≠ maximalIdeal R) :
    (algebraMap R Ω '' (maximalIdeal R : Set R)).Infinite := by sorry
