-- Prove2me | Theorems.hex_06.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdelicUnitaryGroups_ratPts_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.ratPts_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:18:24.775369+00:00
-- url     : https://prove2.me/theorems/063ca441-f384-44ff-a5e0-9a7563b63dcc
-- title:
--   Adelic Unitary Groups: rat Pts eq
-- statement:
--   The Adelic Unitary Groups construction uses the rat Pts eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/AdelicUnitaryGroups.lean#L618-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/AdelicUnitaryGroups.lean#L618-L622

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)

theorem GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.ratPts_eq : ratPts hc V = HFinIn (AF F) hc.sig V.gram := by sorry
