-- Prove2me | Theorems.hex_44.hex_bd.Thm_GlobalTheory_ChernCalc_DensTop_dens_prod
-- name    : GlobalTheory.ChernCalc.DensTop.dens_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:19:47.925593+00:00
-- url     : https://prove2.me/theorems/44bdfb99-bfe5-552f-b8c4-9ad1d53c7b3e
-- title:
--   Dens Top: dens prod
-- statement:
--   The Dens Top construction uses the dens prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityComplexFormAevalDzWedgeDzbar.lean#L68-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityComplexFormAevalDzWedgeDzbar.lean#L68-L110

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficient
import Definitions.hex_8b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityComplexFormAevalDzWedgeDzbar
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory.CxForm GlobalTheory.GoodMetric GlobalTheory.CxForm.DensPow GlobalTheory.GrassModel GlobalTheory.GrassModel.TopRead
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.DensTop
variable {n : ℕ}

theorem GlobalTheory.ChernCalc.DensTop.dens_prod {m : ℕ} (x : Fin m → Fin n × Fin n) :
    dens ((∏ j, sym (x j) : Ev n) : Alt n) =
      topForm n m (fun j => Pi.single (x j).1 1) * topForm n m (fun j => Pi.single (x j).2 1) /
        (Complex.I / 2) ^ n := by sorry
