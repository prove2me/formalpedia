-- Prove2me | Theorems.hex_37.hex_31.Thm_UpperTheory_V_Ws_Lab_parEig
-- name    : UpperTheory.V.Ws.Lab.parEig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:09.454886+00:00
-- url     : https://prove2.me/theorems/37318c59-e545-52a2-83b9-040d8df286b1
-- title:
--   Lab: par Eig
-- statement:
--   The Lab construction uses the par Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/ParEig.lean#L32-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/ParEig.lean#L32-L75

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_99.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_ParEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Lab.parEig :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (X v : M4 R) (d : Fin 4 → R), (∀ i j, i ≠ j → X i j ∈ maximalIdeal R) →
      (∀ i j, i ≠ j → IsUnit (X i i - X j j)) → Cg (maximalIdeal R) v 1 → X * v = v * Matrix.diagonal d → Par X → Par v := by sorry
