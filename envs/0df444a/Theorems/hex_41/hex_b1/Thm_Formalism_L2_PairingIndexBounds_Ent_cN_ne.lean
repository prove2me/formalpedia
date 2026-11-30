-- Prove2me | Theorems.hex_41.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Ent_cN_ne
-- name    : Formalism.L2.PairingIndexBounds.Ent.cN_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:34:41.18032+00:00
-- url     : https://prove2.me/theorems/41b1b392-098a-5b2d-835e-73c5667f0af9
-- title:
--   Ent: c N ne
-- statement:
--   The Ent construction uses the c N ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L13-L17

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G

theorem Formalism.L2.PairingIndexBounds.Ent.cN_ne (K : Type) [Field K] [CharZero K] {n : ℕ} (ν : Fin n → ℕ) : cN K ν ≠ 0 := by sorry
