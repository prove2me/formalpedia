-- Prove2me | Theorems.hex_2f.hex_3a.Thm_GlobalTheory_PicDiv_pic_divisible
-- name    : GlobalTheory.PicDiv.pic_divisible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:35.188494+00:00
-- url     : https://prove2.me/theorems/2f3ae535-bbc1-5cf4-9cea-68cdb328a36c
-- title:
--   Pic Div: pic divisible
-- statement:
--   The Pic Div construction uses the pic divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicDivisibleDedekindFiniteTypeAlgClosed.lean#L498-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicDivisibleDedekindFiniteTypeAlgClosed.lean#L498-L538

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv

theorem GlobalTheory.PicDiv.pic_divisible : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ c : CommRing.Pic B, ∃ d, d ^ q = c := by sorry
