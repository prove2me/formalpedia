-- Prove2me | Theorems.hex_0d.hex_e5.Thm_UpperTheory_V_ConeExtensionAcyclic_perturb
-- name    : UpperTheory.V.ConeExtensionAcyclic.perturb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:13:31.759619+00:00
-- url     : https://prove2.me/theorems/0de55e87-71b6-59fe-9767-f5fde6131e02
-- title:
--   Cone Extension Acyclic: perturb
-- statement:
--   The Cone Extension Acyclic construction uses the perturb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/Perturb.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/Perturb.lean#L5-L36

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_62.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_Perturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.perturb :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E →L[ℝ] ℝ}, LocFin q → ∀ h ∈ poly q, ∀ k : E, (∀ y, q y h = 1 → q y k = 0) → ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| ≤ ε → h + s • k ∈ poly q := by sorry
