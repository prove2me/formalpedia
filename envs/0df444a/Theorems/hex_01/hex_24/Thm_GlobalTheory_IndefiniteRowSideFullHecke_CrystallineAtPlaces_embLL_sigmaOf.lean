-- Prove2me | Theorems.hex_01.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineAtPlaces_embLL_sigmaOf
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineAtPlaces.embLL_sigmaOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:23:00.056312+00:00
-- url     : https://prove2.me/theorems/01248a0b-40d2-5227-84ed-37c5acb0f242
-- title:
--   Crystalline At Places: emb LL sigma Of
-- statement:
--   The Crystalline At Places construction uses the emb LL sigma Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/CrystallineAtPlaces.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/CrystallineAtPlaces.lean#L99-L102

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CrystallineAtPlaces
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits NumberField IsDedekindDomain GlobalTheory.HTW
variable (D : D7)
variable {D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CrystallineAtPlaces.embLL_sigmaOf (g : D.R.GG) (x : D.host.E) :
    D.what₂.embLL (D.embE (D.host.sigmaOf g x)) = D.host.emb g x := by sorry
