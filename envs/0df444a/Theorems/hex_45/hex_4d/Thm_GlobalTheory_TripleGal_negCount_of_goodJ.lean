-- Prove2me | Theorems.hex_45.hex_4d.Thm_GlobalTheory_TripleGal_negCount_of_goodJ
-- name    : GlobalTheory.TripleGal.negCount_of_goodJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:07:38.315659+00:00
-- url     : https://prove2.me/theorems/454de099-112f-568d-b0cd-2e9041f309c8
-- title:
--   Triple Gal: neg Count of good J
-- statement:
--   The Triple Gal construction uses the neg Count of good J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateNegativeJumpCountOfGoodHodgeJumps.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateNegativeJumpCountOfGoodHodgeJumps.lean#L26-L35

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_50.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDdRAndFilZeroOfJumpMultisetStatement
import Definitions.hex_e4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComplexReadingLocalEmbeddingStatement
import Definitions.hex_a6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.TripleGal

theorem GlobalTheory.TripleGal.negCount_of_goodJ : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), ∀ (ι : FractionRing (D.ntw.O0 i) →+* ℂ) (J : (D.host.E →+* ℂ) → Multiset ℤ), HodgeL bkP i s → JumpsAre bkP i s ι J → GoodJ D J → NegCount bkP i s := by sorry
