-- Prove2me | Theorems.hex_3c.hex_2d.Thm_Formalism_ExponentWindows_E_LC_linExt_extL
-- name    : Formalism.ExponentWindows.E.LC.linExt_extL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:44:21.633135+00:00
-- url     : https://prove2.me/theorems/3c2d82fa-78cf-4a78-bb00-0bc633f03687
-- title:
--   LC: lin Ext ext L
-- statement:
--   The LC construction uses the lin Ext ext L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L248-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L248-L260

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}

theorem Formalism.ExponentWindows.E.LC.linExt_extL {r₁ r₂ : ℕ} (lam : (Fin r₂ → O) →ₗ[O] O)
    (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (y : Fin r₁ → PowerSeries O) :
    linExt lam (extL prL y) = linExt (lam ∘ₗ prL) y := by sorry
