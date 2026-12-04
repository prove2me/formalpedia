-- Prove2me | Theorems.hex_33.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeClassification_exists_last
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification.exists_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:34.602796+00:00
-- url     : https://prove2.me/theorems/339a7cc8-9216-525b-bf82-225c0bc6f4a1
-- title:
--   Degree Classification: exists last
-- statement:
--   The Degree Classification construction uses the exists last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteIndexDimensionCounts.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteIndexDimensionCounts.lean#L84-L85

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification.exists_last (D : D7) : ∃ i : Fin D.R.m, (i : ℕ) + 1 = D.R.m := by sorry
