-- Prove2me | Theorems.hex_01.hex_10.Thm_Formalism_PairingDivisionLocalBalance_intValuation_eq_exp
-- name    : Formalism.PairingDivisionLocalBalance.intValuation_eq_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:18:04.271064+00:00
-- url     : https://prove2.me/theorems/0110bff7-a668-474b-9db7-b7306d01c4d1
-- title:
--   Pairing Division Local Balance: int Valuation eq exp
-- statement:
--   The Pairing Division Local Balance construction uses the int Valuation eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PairingDivisors/PairingDivisorProofs/ValAdd.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PairingDivisors/PairingDivisorProofs/ValAdd.lean#L22-L28

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_02.hex_8b.Def_Formalism_PairingDivisors_StatementN
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw conjPl)
open Formalism Formalism.PairingDivisionLocalBalance
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.PairingDivisionLocalBalance.intValuation_eq_exp (w : Pl K) (x : 𝓞 K) (hx : x ≠ 0) :
    w.intValuation x = WithZero.exp (-(vw w (x : K))) := by sorry
