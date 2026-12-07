-- Prove2me | Theorems.hex_43.hex_65.Thm_UpperTheory_V_Ws_Lab_luSp
-- name    : UpperTheory.V.Ws.Lab.luSp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:46.2355+00:00
-- url     : https://prove2.me/theorems/436503e5-45f0-5326-b76d-5d34b91ed18d
-- title:
--   Lab: lu Sp
-- statement:
--   The Lab construction uses the lu Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/LowAdj.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/LowAdj.lean#L33-L56

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_2b.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_LowAdj
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Lab.luSp :
    ∀ (R : Type) [CommRing R] (u : M4 R), IsGSp 1 u → IsUnit (u 0 0) → IsUnit (u 0 0 * u 1 1 - u 0 1 * u 1 0) →
      ∃ n b : M4 R, IsLow n ∧ IsGSp 1 b ∧ IsUp b ∧ u = n * b := by sorry
