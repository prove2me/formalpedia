-- Prove2me | Theorems.hex_02.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardHermitianSpace_baseLat_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.baseLat_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:18.373032+00:00
-- url     : https://prove2.me/theorems/024bc8db-505c-5747-9c1f-fae219a05e8a
-- title:
--   Standard Hermitian Space: base Lat eq
-- statement:
--   The Standard Hermitian Space construction uses the base Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/StandardHermitianSpace.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/StandardHermitianSpace.lean#L27-L37

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice NumberField Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.baseLat_eq {T : Type} {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) (i : Fin D.R.m) :
    (L.ΛV i : Set (Fin (Vc D i).rank → D.host.E)) = L0c D (Vc D i) := by sorry
