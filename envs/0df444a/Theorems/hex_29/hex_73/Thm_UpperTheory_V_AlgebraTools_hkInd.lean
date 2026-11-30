-- Prove2me | Theorems.hex_29.hex_73.Thm_UpperTheory_V_AlgebraTools_hkInd
-- name    : UpperTheory.V.AlgebraTools.hkInd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:10.620235+00:00
-- url     : https://prove2.me/theorems/2973b9b0-886e-56d3-904f-1c8ce9765193
-- title:
--   Algebra Tools: hk Ind
-- statement:
--   The Algebra Tools construction uses the hk Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkInd.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkInd.lean#L6-L42

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_6a.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqOneOfStrictMono
import Definitions.hex_d3.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkInd :
    ∀ (n : ℕ) (p : Perm (Fin n) → Prop), p 1 →
      (∀ (a c : Fin n), a.val + 1 = c.val → ∀ w : Perm (Fin n), w⁻¹ a < w⁻¹ c → p w → p (swap a c * w)) → ∀ w, p w := by sorry
