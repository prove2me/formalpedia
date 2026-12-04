-- Prove2me | Theorems.hex_19.hex_d3.Thm_GlobalTheory_DarbouxSymp_gram_star_eq
-- name    : GlobalTheory.DarbouxSymp.gram_star_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:18:00.386955+00:00
-- url     : https://prove2.me/theorems/19d3c632-1f1b-5af8-ac31-78a1d76f8448
-- title:
--   Darboux Symp: gram star eq
-- statement:
--   The Darboux Symp construction uses the gram star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHomTransposeGramDarboux.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHomTransposeGramDarboux.lean#L19-L20

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_1a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarboux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DarbouxSymp
variable {D : D7}

theorem GlobalTheory.DarbouxSymp.gram_star_eq (V : HSp D) (i j) : star (V.gram i j) = V.gram j i := by sorry
