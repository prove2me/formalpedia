-- Prove2me | Theorems.hex_1c.hex_50.Thm_GlobalTheory_mvExp_coeff_apply
-- name    : GlobalTheory.mvExp_coeff_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:14:02.883714+00:00
-- url     : https://prove2.me/theorems/1c503e4a-313e-452a-b7b1-03efb0535027
-- title:
--   Global Theory: mv Exp coeff apply
-- statement:
--   The Global Theory construction uses the mv Exp coeff apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MfactMulCoeffMvExpLinear.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MfactMulCoeffMvExpLinear.lean#L14-L16

import Mathlib
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_af.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MfactMulCoeffMvExpLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open GlobalTheory
variable {C : Type} [Field C] [CharZero C] {σ : Type}
omit [CharZero C]

theorem GlobalTheory.mvExp_coeff_apply (a : MvPowerSeries σ C) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (mvExp a) =
      ∑ k ∈ Finset.range (m.degree + 1), MvPowerSeries.coeff m (a ^ k) / (k.factorial : C) := by sorry
