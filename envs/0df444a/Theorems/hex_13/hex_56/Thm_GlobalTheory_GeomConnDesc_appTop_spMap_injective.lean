-- Prove2me | Theorems.hex_13.hex_56.Thm_GlobalTheory_GeomConnDesc_appTop_spMap_injective
-- name    : GlobalTheory.GeomConnDesc.appTop_spMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:21:03.301718+00:00
-- url     : https://prove2.me/theorems/1356f297-2d38-5139-8087-616c4d3c0b50
-- title:
--   Geom Conn Desc: app Top sp Map injective
-- statement:
--   The Geom Conn Desc construction uses the app Top sp Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedSpaceOfFinGenSubfieldBaseChanges.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedSpaceOfFinGenSubfieldBaseChanges.lean#L25-L35

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Definitions.hex_8a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentOfClopen
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedSpaceOfFinGenSubfieldBaseChanges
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
open GlobalTheory GlobalTheory.GeomConnDesc

theorem GlobalTheory.GeomConnDesc.appTop_spMap_injective {A B : Type} [CommRing A] [CommRing B] (j : A →+* B)
    (hj : Function.Injective j) : Function.Injective (spMap j).appTop.hom := by sorry
