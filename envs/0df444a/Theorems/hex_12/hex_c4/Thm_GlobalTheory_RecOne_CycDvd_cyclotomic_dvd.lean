-- Prove2me | Theorems.hex_12.hex_c4.Thm_GlobalTheory_RecOne_CycDvd_cyclotomic_dvd
-- name    : GlobalTheory.RecOne.CycDvd.cyclotomic_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:17:14.969611+00:00
-- url     : https://prove2.me/theorems/12c4dd53-2c30-5018-89cc-41a6db9a1378
-- title:
--   Cyc Dvd: cyclotomic dvd
-- statement:
--   The Cyc Dvd construction uses the cyclotomic dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicDvdOfAevalPrimitiveRootInertiaFixed.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicDvdOfAevalPrimitiveRootInertiaFixed.lean#L33-L61

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_a2.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicDvdOfAevalPrimitiveRootInertiaFixed
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
open GlobalTheory GlobalTheory.RecOne GlobalTheory.RecOne.CycDvd

theorem GlobalTheory.RecOne.CycDvd.cyclotomic_dvd : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (n : ℕ) (z : A), IsPrimitiveRoot (z : Ω) (l ^ n) → ∀ R : Polynomial (fixA A), Polynomial.aeval z R = 0 → Polynomial.cyclotomic (l ^ n) (fixA A) ∣ R := by sorry
