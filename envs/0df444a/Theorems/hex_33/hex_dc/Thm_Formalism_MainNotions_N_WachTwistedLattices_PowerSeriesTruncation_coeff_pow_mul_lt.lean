-- Prove2me | Theorems.hex_33.hex_dc.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_coeff_pow_mul_lt
-- name    : Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_pow_mul_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:38:41.798483+00:00
-- url     : https://prove2.me/theorems/33dc7dd7-37cf-42d7-b079-1111ab1d0e96
-- title:
--   Power Series Truncation: coeff pow mul lt
-- statement:
--   The Power Series Truncation construction uses the coeff pow mul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L21-L25

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_pow_mul_lt {Y : PowerSeries O} (hY : constantCoeff Y = 0) {n d : ℕ} (h : d < n)
    (p : PowerSeries O) : coeff d (Y ^ n * p) = 0 := by sorry
