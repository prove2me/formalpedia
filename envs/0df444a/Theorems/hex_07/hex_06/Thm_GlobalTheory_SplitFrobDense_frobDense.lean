-- Prove2me | Theorems.hex_07.hex_06.Thm_GlobalTheory_SplitFrobDense_frobDense
-- name    : GlobalTheory.SplitFrobDense.frobDense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:52:44.888539+00:00
-- url     : https://prove2.me/theorems/0706d381-ae1b-4600-bdde-b7a0150b049d
-- title:
--   Split Frob Dense: frob Dense
-- statement:
--   The Split Frob Dense construction uses the frob Dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntSubMem.lean#L43-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntSubMem.lean#L43-L72

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SplitFrobDense

theorem GlobalTheory.SplitFrobDense.frobDense : ∀ D : D7, GlobalTheory.TwSys.Cheb → FrobDense D := by sorry
