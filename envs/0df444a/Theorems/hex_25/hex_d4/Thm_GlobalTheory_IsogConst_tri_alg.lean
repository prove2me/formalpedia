-- Prove2me | Theorems.hex_25.hex_d4.Thm_GlobalTheory_IsogConst_tri_alg
-- name    : GlobalTheory.IsogConst.tri_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:12:50.222611+00:00
-- url     : https://prove2.me/theorems/25d47a8d-d888-5dd5-b37c-c8b9664198b4
-- title:
--   Isog Const: tri alg
-- statement:
--   The Isog Const construction uses the tri alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L78-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L78-L145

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
open Polynomial

theorem GlobalTheory.IsogConst.tri_alg (n : ℕ) (b : ℕ → ℕ → ℂ) (hb : ∀ i k, b i k ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hb0 : ∀ i, b i 0 = 1) (q : ℕ → ℂ) (t : ℂ)
    (h : ∀ k ≤ n + 1, t ^ k / (k.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1), q i * (if i ≤ k then b i (k - i) else 0)) :
    t ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by sorry
