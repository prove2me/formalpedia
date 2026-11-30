-- Prove2me | Theorems.hex_21.hex_3c.Thm_Formalism_MainNotions_LeviCoordinates_sub_ge_of_spaced_seq
-- name    : Formalism.MainNotions.LeviCoordinates.sub_ge_of_spaced_seq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:40.094128+00:00
-- url     : https://prove2.me/theorems/213cb368-1467-45f6-b951-90c5b4e326c5
-- title:
--   Levi Coordinates: sub ge of spaced seq
-- statement:
--   The Levi Coordinates construction uses the sub ge of spaced seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L153-L164

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH

theorem Formalism.MainNotions.LeviCoordinates.sub_ge_of_spaced_seq {m : ℕ} {g : ℤ} (hg : 0 ≤ g) (b : ℕ → ℤ) (hb : ∀ i, i + 1 < m → g ≤ b (i + 1) - b i) :
    ∀ i j, i < j → j < m → g ≤ b j - b i := by sorry
