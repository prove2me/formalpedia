-- Prove2me | Theorems.hex_35.hex_f7.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg_mulCv__e74ce7a98ca2
-- name    : P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg_mulCv__e74ce7a98ca2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:28.222049+00:00
-- url     : https://prove2.me/theorems/35f721c5-cb0a-5731-a388-7ffa90ccddd8
-- title:
--   P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term lg mul Cv  e74ce7a98ca2: P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term lg mul Cv  e74ce7a98ca2
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term lg mul Cv  e74ce7a98ca2 construction uses the P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term lg mul Cv  e74ce7a98ca2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L58-L75

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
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
open Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg_mulCv__e74ce7a98ca2 (Y : FBChart C V O dd) {γ : Fin dd → PowerSeries C}
    (hγ0 : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (n : ℕ) (j : Fin dd) :
    MvPowerSeries.subst (fun k => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (mulL Y.B.G.F n k))
        (un1 (Y.lg j)) = (n : C) • alongCv γ (un1 (Y.lg j)) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«LogarithmSeriesLinearTerm».«lg_mulCv'» := P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg_mulCv__e74ce7a98ca2
