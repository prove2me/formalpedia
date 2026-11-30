-- Prove2me | Theorems.hex_06.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_tower_hyp_of_integer_params
-- name    : Formalism.MainNotions.LeviCoordinates.tower_hyp_of_integer_params
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:28:09.097749+00:00
-- url     : https://prove2.me/theorems/066be3aa-0ef0-4cd6-a4a4-ffaa2bee6fd8
-- title:
--   Levi Coordinates: tower hyp of integer params
-- statement:
--   The Levi Coordinates construction uses the tower hyp of integer params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L199-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L199-L348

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

theorem Formalism.MainNotions.LeviCoordinates.tower_hyp_of_integer_params (D : D7) (X : ThetaX D) (t : ℕ) (h1 : Odd t) (h2 : D.R.r + 5 ≤ t) (h18 : 1801 ≤ D.R.r + t) (uZ : Fin D.R.k → ℤ)
    (vZ : Fin (D.R.k - 1) → ℤ) (bN : ℕ → ℤ)
    (huv : ∀ i : Fin (D.R.k - 1), vZ i ≤ uZ ⟨i.1, by omega⟩ ∧ uZ ⟨i.1 + 1, by omega⟩ < vZ i)
    (hub : ∀ i, -bN 0 ≤ uZ i)
    (hb : ∀ i, i + 1 < D.R.m → 2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4 ≤ bN (i + 1) - bN i) :
    Hyp3 X (towerOfIntegers D X t h1 h2 uZ vZ bN (2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4)) := by sorry
