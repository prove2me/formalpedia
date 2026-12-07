-- Prove2me | Theorems.hex_2e.hex_a5.Thm_GlobalTheory_T_epsilon_sub_one_dvd_ainf_coeff_zero_of_theta_vanishing
-- name    : GlobalTheory.T.epsilon_sub_one_dvd_ainf_coeff_zero_of_theta_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:22.299525+00:00
-- url     : https://prove2.me/theorems/2ea56a74-4ef5-5942-a46b-83a01575a1ce
-- title:
--   T: epsilon sub one dvd ainf coeff zero of theta vanishing
-- statement:
--   The T construction uses the epsilon sub one dvd ainf coeff zero of theta vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_a6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKGal
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.epsilon_sub_one_dvd_ainf_coeff_zero_of_theta_vanishing : ∀ (l : ℕ) [Fact l.Prime] (ε : OCb l), IsEps ε → ∀ a : Ainf l, (∀ n : ℕ, Per.θ l (WittVector.frobenius^[n] a) = 0) → (ε - 1) ∣ a.coeff 0 := by sorry
