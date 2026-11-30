-- Prove2me | Theorems.hex_10.hex_22.Thm_Formalism_L2_Th1_A_chord_rel
-- name    : Formalism.L2.Th1.A.chord_rel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:48:32.592531+00:00
-- url     : https://prove2.me/theorems/1022e722-58f9-42e6-8fc8-7778da83dc0c
-- title:
--   A: chord rel
-- statement:
--   The A construction uses the chord rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTrans.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTrans.lean#L35-L49

import Definitions.hex_45.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementF
import Definitions.hex_00.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
variable {A : Type u} [CommRing A]

theorem Formalism.L2.Th1.A.chord_rel {a₁ a₂ a₃ a₄ a₆ x y xP yP t L : A}
    (hE : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    (hEP : yP ^ 2 + a₁ * xP * yP + a₃ * yP = xP ^ 3 + a₂ * xP ^ 2 + a₄ * xP + a₆)
    (ht : t * (x - xP) = 1) (hL : L * (x - xP) = y - yP) :
    (a₄ - 2 * L * (y - L * x) - a₁ * (y - L * x) - a₃ * L)
        - (x * xP + (x + xP) * (L ^ 2 + a₁ * L - a₂ - x - xP)) = 0 ∧
      (a₆ - (y - L * x) ^ 2 - a₃ * (y - L * x))
        + x * xP * (L ^ 2 + a₁ * L - a₂ - x - xP) = 0 := by sorry
