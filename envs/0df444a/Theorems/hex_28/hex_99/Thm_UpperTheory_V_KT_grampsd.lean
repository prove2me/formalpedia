-- Prove2me | Theorems.hex_28.hex_99.Thm_UpperTheory_V_KT_grampsd
-- name    : UpperTheory.V.KT.grampsd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:58.94082+00:00
-- url     : https://prove2.me/theorems/2899e98e-8b3c-4839-80fb-3d55eed4eea4
-- title:
--   KT: grampsd
-- statement:
--   The KT construction uses the grampsd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Grampsd.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Grampsd.lean#L6-L48

import Mathlib
import Definitions.hex_43.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.grampsd :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ), G.IsHermitian →
    (∀ c : ι → ℤ, 0 ≤ (fun i => (c i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (c i : ℝ))) → G.PosSemidef := by sorry
