-- Prove2me | Theorems.hex_22.hex_2c.Thm_UpperTheory_V_KT_grampd
-- name    : UpperTheory.V.KT.grampd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:42.635276+00:00
-- url     : https://prove2.me/theorems/222ca8dc-8507-41b7-bdcb-adc3d11c863d
-- title:
--   KT: grampd
-- statement:
--   The KT construction uses the grampd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Grampd.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Grampd.lean#L8-L50

import Mathlib
import Definitions.hex_21.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramlow
import Definitions.hex_43.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampsd
import Definitions.hex_2d.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampd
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

theorem UpperTheory.V.KT.grampd :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ), G.IsHermitian →
    (∀ c : ι → ℤ, c ≠ 0 → 1 ≤ (fun i => (c i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (c i : ℝ))) →
    G.PosDef ∧ 1 ≤ (4 * (Fintype.card ι : ℝ)) ^ Fintype.card ι * G.det := by sorry
