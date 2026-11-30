-- Prove2me | Theorems.hex_2b.hex_e4.Thm_GlobalTheory_PolFibre_spMap_dual_hom
-- name    : GlobalTheory.PolFibre.spMap_dual_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:46.052162+00:00
-- url     : https://prove2.me/theorems/2be40cb3-81f3-507c-9ef6-13fcbe6eefa4
-- title:
--   Pol Fibre: sp Map dual hom
-- statement:
--   The Pol Fibre construction uses the sp Map dual hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolFibreIdCompCancel.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolFibreIdCompCancel.lean#L28-L31

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory
open GlobalTheory.PolFibre
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem GlobalTheory.PolFibre.spMap_dual_hom (f : R →+* R') : spMap (Chart.dualMapR f) ≫ (epsR R).hom = (epsR R').hom ≫ spMap f := by sorry
