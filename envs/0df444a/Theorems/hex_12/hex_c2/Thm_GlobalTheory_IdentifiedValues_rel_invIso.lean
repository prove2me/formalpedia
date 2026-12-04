-- Prove2me | Theorems.hex_12.hex_c2.Thm_GlobalTheory_IdentifiedValues_rel_invIso
-- name    : GlobalTheory.IdentifiedValues.rel_invIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:15:15.885944+00:00
-- url     : https://prove2.me/theorems/12c2dc4e-532c-5b95-abf7-ab4e047b822e
-- title:
--   Identified Values: rel inv Iso
-- statement:
--   The Identified Values construction uses the rel inv Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsGeometricValuesIsoOfIdentificationDvr.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsGeometricValuesIsoOfIdentificationDvr.lean#L48-L56

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_67.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullback
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitGeneratingSectionPullbackField
import Definitions.hex_d4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.IdentifiedValues
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.ArcTransport GlobalTheory.ValuesPullIso
open GlobalTheory.PsiEvenPull (proj)
open ReciprocityTheory.ChartRestriction.G.DVR (cP)
variable {O : Type} [CommRing O] {N N' : NumD O}

theorem GlobalTheory.IdentifiedValues.rel_invIso (I : NumD.Iso N' N) {c' : N'.Gt} {c : N.Gt} (h : I.Rel c' c) : (invIso I).Rel c c' := by sorry
