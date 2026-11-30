-- Prove2me | Theorems.hex_39.hex_ed.Thm_UpperTheory_V_KH_indPerm
-- name    : UpperTheory.V.KH.indPerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:24:48.165551+00:00
-- url     : https://prove2.me/theorems/39ed09d6-79c7-55a2-b157-b43500c33f42
-- title:
--   KH: ind Perm
-- statement:
--   The KH construction uses the ind Perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/IndPerm.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/IndPerm.lean#L67-L72

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_5f.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_IndPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.indPerm :
    ∀ (G X : Type) [Group G] [MulAction G X] [MulAction.IsPretransitive G X] (x : X),
      Nonempty (Rep.ind (MulAction.stabilizer G x).subtype
        (Rep.trivial ℤ (MulAction.stabilizer G x) ℤ) ≅ permRep G X) := by sorry
