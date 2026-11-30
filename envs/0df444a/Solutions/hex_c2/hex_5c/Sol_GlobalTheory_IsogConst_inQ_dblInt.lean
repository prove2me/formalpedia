-- Prove2me | solution 1 for GlobalTheory.IsogConst.inQ_dblInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:04.79045+00:00
-- url     : https://prove2.me/submissions/c9bfd602-879c-4899-8917-118379118342

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_d8.hex_50.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_HasSecondLogDeriv
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogConst
open PowerSeries
namespace GlobalTheory.IsogConst
theorem _root_.solution {f : PowerSeries ℂ} (hf : InQ f) : InQ (Formalism.L2.Th1.C.dblInt f) := fun k => by
  unfold Formalism.L2.Th1.C.dblInt
  rw [coeff_mk]
  split_ifs
  · exact zero_mem _
  · exact div_mem (hf _) (mul_mem (natCast_mem _ k) (sub_mem (natCast_mem _ k) (one_mem _)))
end GlobalTheory.IsogConst
