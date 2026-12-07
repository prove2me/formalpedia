-- Prove2me | Theorems.hex_17.hex_58.Thm_GlobalTheory_T_integral_of_integral_finite_adele
-- name    : GlobalTheory.T.integral_of_integral_finite_adele
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:30.068478+00:00
-- url     : https://prove2.me/theorems/1758de3c-3ed5-59a4-b3db-0edfad1bcee7
-- title:
--   T: integral of integral finite adele
-- statement:
--   The T construction uses the integral of integral finite adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfIntegralFiniteAdeleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfIntegralFiniteAdeleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdele
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_of_integral_finite_adele : ∀ (K : Type) [Field K] [NumberField K] (x : K), algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ integralFiniteAdeles (𝓞 K) K → ∃ a : 𝓞 K, (a : K) = x := by sorry
