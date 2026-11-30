-- Prove2me | Theorems.hex_45.hex_67.Thm_DiscreteGroups_sglob_DzType_Kon_aC_mod
-- name    : DiscreteGroups.sglob.DzType.Kon.aC_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:43.934207+00:00
-- url     : https://prove2.me/theorems/4567c8bc-9a15-488e-8bb0-818c03b0158b
-- title:
--   Kon: a C mod
-- statement:
--   The Kon construction uses the a C mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L12-L18

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]

theorem DiscreteGroups.sglob.DzType.Kon.aC_mod {n : ℕ} (θ : AlgebraicClosure F →* ℂ) (h : AlgebraicClosure F → ℂ) (l : ℕ) :
    aC n θ h (l % (Nat.card F ^ n - 1)) = aC n θ h l := by sorry
