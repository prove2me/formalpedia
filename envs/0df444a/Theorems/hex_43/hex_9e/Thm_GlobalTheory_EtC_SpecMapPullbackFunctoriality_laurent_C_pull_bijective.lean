-- Prove2me | Theorems.hex_43.hex_9e.Thm_GlobalTheory_EtC_SpecMapPullbackFunctoriality_laurent_C_pull_bijective
-- name    : GlobalTheory.EtC.SpecMapPullbackFunctoriality.laurent_C_pull_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:14:16.394436+00:00
-- url     : https://prove2.me/theorems/439e335a-32e7-5788-8dd0-1cf02535915d
-- title:
--   Spec Map Pullback Functoriality: laurent C pull bijective
-- statement:
--   The Spec Map Pullback Functoriality construction uses the laurent C pull bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselian.lean#L261-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselian.lean#L261-L282

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_07.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfRingEquiv
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Definitions.hex_1d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SpecMapPullbackFunctoriality
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial

theorem GlobalTheory.EtC.SpecMapPullbackFunctoriality.laurent_C_pull_bijective : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], _root_.GlobalTheory.EtC.SH A → IsUnit (q : A) →
    ∀ (T : Type) [CommRing T] [Algebra A T], Module.Finite A T → ∀ i : ℤ,
    Function.Bijective (_root_.GlobalTheory.EtC.pull _ (_root_.GlobalTheory.EtC.spMap (LaurentPolynomial.C : T →+* LaurentPolynomial T)) (_root_.GlobalTheory.EtC.tw q i) 0) := by sorry
