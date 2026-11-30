-- Prove2me | Theorems.hex_2e.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_one_subst_curve
-- name    : Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence.coeff_one_subst_curve
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:33.421129+00:00
-- url     : https://prove2.me/theorems/2e967f37-7096-4332-abcb-96299ff5bf0f
-- title:
--   Self Adjoint Congruence: coeff one subst curve
-- statement:
--   The Self Adjoint Congruence construction uses the coeff one subst curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffOneSubstCurve.lean#L212-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffOneSubstCurve.lean#L212-L258

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence.coeff_one_subst_curve {P : PS C 1 dd} (hPz : MvPowerSeries.constantCoeff P = 0) {γ : Fin dd → PowerSeries C}
    (hγ0 : ∀ j, MvPowerSeries.constantCoeff (γ j) = 0) :
    PowerSeries.coeff 1 (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) P) =
      ∑ j, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) P * PowerSeries.coeff 1 (γ j) := by sorry
