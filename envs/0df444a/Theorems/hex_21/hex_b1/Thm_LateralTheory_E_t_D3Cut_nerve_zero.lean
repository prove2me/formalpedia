-- Prove2me | Theorems.hex_21.hex_b1.Thm_LateralTheory_E_t_D3Cut_nerve_zero
-- name    : LateralTheory.E.t_D3Cut.nerve_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:46.29911+00:00
-- url     : https://prove2.me/theorems/21b1bfc5-e0a2-5976-b951-f5ce7a315972
-- title:
--   t D3 Cut: nerve zero
-- statement:
--   The t D3 Cut construction uses the nerve zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L111-L113

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut

theorem LateralTheory.E.t_D3Cut.nerve_zero {Γ : Type} [Group Γ] {m : ℕ} (g : Fin (m + 1) → Γ) :
    (nerve (SingleObj Γ)).δ 0 (grpSimplex g) = grpSimplex (fun i => g i.succ) := by sorry
