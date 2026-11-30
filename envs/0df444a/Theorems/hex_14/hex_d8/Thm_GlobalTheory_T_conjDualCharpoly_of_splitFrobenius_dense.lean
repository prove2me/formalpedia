-- Prove2me | Theorems.hex_14.hex_d8.Thm_GlobalTheory_T_conjDualCharpoly_of_splitFrobenius_dense
-- name    : GlobalTheory.T.conjDualCharpoly_of_splitFrobenius_dense
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:20:15.84514+00:00
-- url     : https://prove2.me/theorems/14d898b2-1d77-5b86-88d1-827098a6b985
-- title:
--   T: conj Dual Charpoly of split Frobenius dense
-- statement:
--   The T construction uses the conj Dual Charpoly of split Frobenius dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjDualCharpolyOfSplitFrobeniusDenseStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjDualCharpolyOfSplitFrobeniusDenseStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDense
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjDualCharpoly_of_splitFrobenius_dense : ∀ (D : D7), GlobalTheory.TypeLeaf.FrobDense D → ∀ (i : D.ntw.Tw) (s : D.ntw.Sig i), FrobDual i s → CharDual i s := by sorry
