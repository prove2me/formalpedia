-- Prove2me | Theorems.hex_0d.hex_51.Thm_Formalism_MainNotions_FamCore_coverS_carry
-- name    : Formalism.MainNotions.FamCore.coverS_carry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:55:14.255904+00:00
-- url     : https://prove2.me/theorems/0d517529-ac41-5bbc-bc35-3dbe430b3829
-- title:
--   Fam Core: cover S carry
-- statement:
--   The Fam Core construction uses the cover S carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L187-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L187-L205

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

theorem Formalism.MainNotions.FamCore.coverS_carry {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i0 : Fm.Ix x) (av bv : ℕ → ℤ)
    (hc : ∀ t : (Fm.D x i0).host.TT, (Fm.L x i0).aT t = av (t : (Fm.D x i0).R.A).val ∧
      (Fm.L x i0).bT t = bv (t : (Fm.D x i0).R.A).val)
    (u0 : ℕ) (hu : u0 < (Fm.D x i0).R.n) :
    ∃ i : Fm.Ix x, (Fm.D x i).host.u0.val = u0 ∧
      ∀ t : (Fm.D x i).host.TT, (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val := by sorry
