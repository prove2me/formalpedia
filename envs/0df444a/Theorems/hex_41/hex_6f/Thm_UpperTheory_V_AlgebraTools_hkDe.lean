-- Prove2me | Theorems.hex_41.hex_6f.Thm_UpperTheory_V_AlgebraTools_hkDe
-- name    : UpperTheory.V.AlgebraTools.hkDe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:11.235799+00:00
-- url     : https://prove2.me/theorems/416f6b02-87c5-48d7-acbb-82f4b682349f
-- title:
--   Algebra Tools: hk De
-- statement:
--   The Algebra Tools construction uses the hk De property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeEqDet.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeEqDet.lean#L23-L36

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_0d.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeEqDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkDe :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ), De R n ≠ 0 ∧ (∀ w : Perm (Fin n), rename w (De R n) = Perm.sign w • De R n) ∧ ∀ q : R, NN n q ≠ 0 := by sorry
