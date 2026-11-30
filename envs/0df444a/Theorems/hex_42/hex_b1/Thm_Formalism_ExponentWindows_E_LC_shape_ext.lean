-- Prove2me | Theorems.hex_42.hex_b1.Thm_Formalism_ExponentWindows_E_LC_shape_ext
-- name    : Formalism.ExponentWindows.E.LC.shape_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:04:14.892553+00:00
-- url     : https://prove2.me/theorems/42b1309e-d82c-4330-ab13-44215dfa4b04
-- title:
--   LC: shape ext
-- statement:
--   The LC construction uses the shape ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L437-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L437-L463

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

theorem Formalism.ExponentWindows.E.LC.shape_ext {O : Type} [CommRing O] [Nontrivial O] (B : Base O) (ell : ℕ) (hℓ : 2 ≤ B.ℓ)
    (hsh : B.PShape ell) :
    ∃ (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O), (∀ s, (E s).Monic) ∧
      (∀ s, (E s).natDegree = B.ℓ ^ s) ∧ (∀ s, ∀ i < B.ℓ ^ s, (B.ℓ : O) ∣ (E s).coeff i) ∧
      (∀ s, Associated ((E s).coeff 0) (B.ℓ : O)) ∧ (∀ s, IsUnit (u s)) ∧
      ∀ s < ell, B.p s = u s * (E s : PowerSeries O) := by sorry
