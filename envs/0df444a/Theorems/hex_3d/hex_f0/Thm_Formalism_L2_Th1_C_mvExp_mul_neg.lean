-- Prove2me | Theorems.hex_3d.hex_f0.Thm_Formalism_L2_Th1_C_mvExp_mul_neg
-- name    : Formalism.L2.Th1.C.mvExp_mul_neg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:24:00.067612+00:00
-- url     : https://prove2.me/theorems/3df0f502-fefc-44de-bb98-da58d355affa
-- title:
--   C: mv Exp mul neg
-- statement:
--   The C construction uses the mv Exp mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/CoeffPowEqZeroOfCc.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/CoeffPowEqZeroOfCc.lean#L184-L187

import Definitions.hex_0d.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IntBinomScalar
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
variable {K : Type} [Field K] [CharZero K] {σ : Type}

theorem Formalism.L2.Th1.C.mvExp_mul_neg {f : MvPowerSeries σ K} (hf : MvPowerSeries.constantCoeff f = 0) :
    mvExp f * mvExp (-f) = 1 := by sorry
