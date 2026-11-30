-- Prove2me | Theorems.hex_27.hex_14.Thm_UpperTheory_Reformulated_B_Qj9_radFin_adjoin_stable
-- name    : UpperTheory.Reformulated.B.Qj9.radFin_adjoin_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:22.338818+00:00
-- url     : https://prove2.me/theorems/271420c1-1027-45f7-a3b4-de19d4f96cb4
-- title:
--   Qj9: rad Fin adjoin stable
-- statement:
--   The Qj9 construction uses the rad Fin adjoin stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RadFinAdjoinStable.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RadFinAdjoinStable.lean#L8-L25

import Mathlib
import Definitions.hex_80.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RadFinAdjoinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj9.radFin_adjoin_stable :
    ∀ {M : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module ℂ M] (Op : Set (Module.End ℂ M)) (P : Submodule ℂ M),
      UpperTheory.Reformulated.B.Qj9.Stable Op P → ∀ e ∈ Algebra.adjoin ℂ Op, ∀ x ∈ P, (e : M → M) x ∈ P := by sorry
