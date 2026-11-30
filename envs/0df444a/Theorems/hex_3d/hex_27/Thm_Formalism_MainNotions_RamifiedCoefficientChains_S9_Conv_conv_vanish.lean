-- Prove2me | Theorems.hex_3d.hex_27.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Conv_conv_vanish
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:58.521893+00:00
-- url     : https://prove2.me/theorems/3d272c5a-77cc-45df-ac4a-7adab8fdd398
-- title:
--   Conv: conv vanish
-- statement:
--   The Conv construction uses the conv vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L11-L20

import Mathlib
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_vanish (g : PowerSeries L) (f : ℤ → M) (m : ℤ) (hf : ∀ k < m, f k = 0) (e : ℕ)
    (hg : (PowerSeries.X : PowerSeries L) ^ e ∣ g) (k : ℤ) (hk : k < m + e) : conv g f k = 0 := by sorry
