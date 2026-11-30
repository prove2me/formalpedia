-- Prove2me | Theorems.hex_2a.hex_e6.Thm_Formalism_MainNotions_FamCore_coverU_hyp_self
-- name    : Formalism.MainNotions.FamCore.coverU_hyp_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:11:16.891339+00:00
-- url     : https://prove2.me/theorems/2ae666a1-20fc-4de7-bdd3-3c54a988d0e1
-- title:
--   Fam Core: cover U hyp self
-- statement:
--   The Fam Core construction uses the cover U hyp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L207-L212

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.FamCore.coverU_hyp_self {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i0 : Fm.Ix x) :
    ∃ a b : ℕ → ℤ,
      (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (a t) ∧ (Fm.L x i0).sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ Fm.bTop x) ∧
      ∀ t : (Fm.D x i0).host.TT, a (t : (Fm.D x i0).R.A).val = (Fm.L x i0).aT t ∧
        b (t : (Fm.D x i0).R.A).val = (Fm.L x i0).bT t := by sorry
