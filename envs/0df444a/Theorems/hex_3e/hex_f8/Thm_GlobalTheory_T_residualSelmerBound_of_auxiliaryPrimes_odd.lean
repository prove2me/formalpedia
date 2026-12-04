-- Prove2me | Theorems.hex_3e.hex_f8.Thm_GlobalTheory_T_residualSelmerBound_of_auxiliaryPrimes_odd
-- name    : GlobalTheory.T.residualSelmerBound_of_auxiliaryPrimes_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:45.689851+00:00
-- url     : https://prove2.me/theorems/3ef8dd87-ee8f-5bbc-8202-e2f86f97fc30
-- title:
--   T: residual Selmer Bound of auxiliary Primes odd
-- statement:
--   The T construction uses the residual Selmer Bound of auxiliary Primes odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerBoundOfAuxiliaryPrimesOddStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerBoundOfAuxiliaryPrimesOddStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOdd
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residualSelmerBound_of_auxiliaryPrimes_odd : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → GreenbergWiles → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), ResidualBoundOddPrimes bkP := by sorry
