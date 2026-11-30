-- Prove2me | Theorems.hex_45.hex_d1.Thm_GlobalTheory_NearLowerCompare_subsingleton_GA
-- name    : GlobalTheory.NearLowerCompare.subsingleton_GA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:55:57.966428+00:00
-- url     : https://prove2.me/theorems/45d1f1bc-8ed5-579a-a61d-6b2d3b6cb46f
-- title:
--   Near Lower Compare: subsingleton GA
-- statement:
--   The Near Lower Compare construction uses the subsingleton GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L49-L53

import Mathlib
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NearLowerCompare
open Formalism.MainNotions.S GlobalTheory.Count Formalism.HN
variable (I : AutInst)

theorem GlobalTheory.NearLowerCompare.subsingleton_GA (hn : I.n = 0) : Subsingleton I.GA := by sorry
