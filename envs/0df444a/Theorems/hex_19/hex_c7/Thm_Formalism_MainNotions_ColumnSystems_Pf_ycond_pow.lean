-- Prove2me | Theorems.hex_19.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:49:33.756271+00:00
-- url     : https://prove2.me/theorems/19c7c59c-1245-48cc-90d4-cb496a0660c1
-- title:
--   Pf: ycond pow
-- statement:
--   The Pf construction uses the ycond pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L195-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L195-L205

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_pow (LL : ChainLetters N) (j : ℕ) (z : ℤ) {f : MvPolynomial (Fin N × Fin r) K}
    (hf : f ∈ YCond K (r := r) LL j (z : WithTop ℤ)) (n : ℕ) :
    f ^ n ∈ YCond K (r := r) LL j (((n : ℤ) * z : ℤ) : WithTop ℤ) := by sorry
