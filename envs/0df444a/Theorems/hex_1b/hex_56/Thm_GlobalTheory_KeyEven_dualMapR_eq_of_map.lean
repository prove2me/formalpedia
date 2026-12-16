-- Prove2me | Theorems.hex_1b.hex_56.Thm_GlobalTheory_KeyEven_dualMapR_eq_of_map
-- name    : GlobalTheory.KeyEven.dualMapR_eq_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:39:59.433208+00:00
-- url     : https://prove2.me/theorems/1b564ad8-c31b-58eb-8f74-86c69d7d7bd3
-- title:
--   Key Even: dual Map R eq of map
-- statement:
--   The Key Even construction uses the dual Map R eq of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitTraitsOfUniformisedTraits.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitTraitsOfUniformisedTraits.lean#L24-L38

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledIsoPreservingRigidificationStatement
import Definitions.hex_13.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTransportAlongGeneratingIsoStatement
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCancelPulledBundlesGermsStatement
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMapsSecPullOfPointwiseGermsStatement
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoPreservesRigidificationAtOriginStatement
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_f8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitTraitsOfUniformisedTraits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KeyEven

theorem GlobalTheory.KeyEven.dualMapR_eq_of_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (F : DualNumber R →+* DualNumber R')
    (h1 : ∀ a, F (algebraMap R _ a) = algebraMap R' _ (f a)) (h2 : F DualNumber.eps = DualNumber.eps) :
    F = Chart.dualMapR f := by sorry
