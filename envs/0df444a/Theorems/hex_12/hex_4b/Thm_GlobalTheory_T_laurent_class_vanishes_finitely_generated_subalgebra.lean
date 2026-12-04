-- Prove2me | Theorems.hex_12.hex_4b.Thm_GlobalTheory_T_laurent_class_vanishes_finitely_generated_subalgebra
-- name    : GlobalTheory.T.laurent_class_vanishes_finitely_generated_subalgebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:31.129587+00:00
-- url     : https://prove2.me/theorems/124bb4e8-20ec-5d59-9105-35c869d4f372
-- title:
--   T: laurent class vanishes finitely generated subalgebra
-- statement:
--   The T construction uses the laurent class vanishes finitely generated subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebraStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebraStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebra
import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitary
import Definitions.hex_8a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laurent_class_vanishes_finitely_generated_subalgebra : ∀ (q : ℕ) (A S : Type) [CommRing A] [CommRing S] [Algebra A S], IsUnit (q : A) → ∀ (n i : ℤ) (x : Ht q (sp (LaurentPolynomial A)) n i), pull _ (spMap (laurentMap (algebraMap A S))) _ _ x = 0 → ∃ t : Finset S, pull _ (spMap (laurentMap (algebraMap A (Algebra.adjoin A (t : Set S))))) _ _ x = 0 := by sorry
