-- Prove2me | Theorems.hex_39.hex_15.Thm_GlobalTheory_T_mahler_minus_cone_integral_indep
-- name    : GlobalTheory.T.mahler_minus_cone_integral_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:59:47.059473+00:00
-- url     : https://prove2.me/theorems/3915bad3-23f1-584a-9d74-cada599bc97e
-- title:
--   T: mahler minus cone integral indep
-- statement:
--   The T construction uses the mahler minus cone integral indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMinusConeIntegralIndepStatement.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMinusConeIntegralIndepStatement.lean#L15-L20

import Mathlib
import Definitions.hex_dc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndep
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_ec.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumConeStatement
import Definitions.hex_68.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroupsStatement
import Definitions.hex_17.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRowsStatement
import Definitions.hex_4e.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecializationStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Definitions.hex_11.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndepStatement
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mahler_minus_cone_integral_indep : ∀ (n e δ : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (g : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (u u' : Fin n → ℂ),
  IsProjPrime W → IsChowForm W (e + 1) g → IsMultiHomog δ g → linForm u ∉ W → linForm u' ∉ W →
    mahler h e (specFirst g u) - coneIntegral h W e (fsLog h u) =
      mahler h e (specFirst g u') - coneIntegral h W e (fsLog h u') := by sorry
