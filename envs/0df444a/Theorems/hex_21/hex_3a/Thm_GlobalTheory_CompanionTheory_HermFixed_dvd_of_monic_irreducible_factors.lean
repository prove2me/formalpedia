-- Prove2me | Theorems.hex_21.hex_3a.Thm_GlobalTheory_CompanionTheory_HermFixed_dvd_of_monic_irreducible_factors
-- name    : GlobalTheory.CompanionTheory.HermFixed.dvd_of_monic_irreducible_factors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:02.162426+00:00
-- url     : https://prove2.me/theorems/213a0f51-4399-5f34-a72e-2e0becd44679
-- title:
--   Herm Fixed: dvd of monic irreducible factors
-- statement:
--   The Herm Fixed construction uses the dvd of monic irreducible factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvolutionCompatiblePolynomial.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvolutionCompatiblePolynomial.lean#L15-L30

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Definitions.hex_39.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CTAevalMulEq
import Definitions.hex_ae.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvolutionCompatiblePolynomial
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermFixed

theorem GlobalTheory.CompanionTheory.HermFixed.dvd_of_monic_irreducible_factors {K : Type} [Field K] {P d : K[X]} (hs : P.Separable)
    (h : ∀ Q : K[X], Q.Monic → Irreducible Q → Q ∣ P → Q ∣ d) : P ∣ d := by sorry
