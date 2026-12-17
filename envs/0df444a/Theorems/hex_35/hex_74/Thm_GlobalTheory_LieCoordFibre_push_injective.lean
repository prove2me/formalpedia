-- Prove2me | Theorems.hex_35.hex_74.Thm_GlobalTheory_LieCoordFibre_push_injective
-- name    : GlobalTheory.LieCoordFibre.push_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:42:18.18658+00:00
-- url     : https://prove2.me/theorems/3574d841-9128-554b-a01d-88ec887cea99
-- title:
--   Lie Coord Fibre: push injective
-- statement:
--   The Lie Coord Fibre construction uses the push injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieCoordinatesOnFieldFibresLocalRing.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieCoordinatesOnFieldFibresLocalRing.lean#L57-L59

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_e5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLieBasisOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_0d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieCoordinatesOnFieldFibresLocalRing
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_ChartBaseChange_push_injective
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_CoordAdd_push_injective
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieCoordFibre
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD dualMapR)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
  {k : Type} [Field k] (f : R →+* k)

theorem GlobalTheory.LieCoordFibre.push_injective : Function.Injective (pushHom (isGrpPullback_pullback G (spMap f)) (epsR k)) := by sorry
