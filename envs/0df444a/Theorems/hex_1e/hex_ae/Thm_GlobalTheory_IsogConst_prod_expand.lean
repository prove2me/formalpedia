-- Prove2me | Theorems.hex_1e.hex_ae.Thm_GlobalTheory_IsogConst_prod_expand
-- name    : GlobalTheory.IsogConst.prod_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:12:49.461566+00:00
-- url     : https://prove2.me/theorems/1eaef0ad-be62-56e6-9d79-09bccfb60f2c
-- title:
--   Isog Const: prod expand
-- statement:
--   The Isog Const construction uses the prod expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L147-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L147-L180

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

theorem GlobalTheory.IsogConst.prod_expand {ι : Type} (A Y : PowerSeries ℂ) (s : Finset ι) (c : ι → ℂ) :
    ∃ q : ℕ → ℂ, ∏ i ∈ s, (A - C (c i) * Y) =
      ∑ i ∈ Finset.range (s.card + 1), C (q i) * Y ^ i * A ^ (s.card - i) := by sorry
