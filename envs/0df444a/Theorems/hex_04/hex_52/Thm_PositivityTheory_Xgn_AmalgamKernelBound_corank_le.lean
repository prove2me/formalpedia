-- Prove2me | Theorems.hex_04.hex_52.Thm_PositivityTheory_Xgn_AmalgamKernelBound_corank_le
-- name    : PositivityTheory.Xgn.AmalgamKernelBound.corank_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:55:37.995127+00:00
-- url     : https://prove2.me/theorems/0452fdd6-4b4f-4557-8bba-eee7aa4e76f4
-- title:
--   Amalgam Kernel Bound: corank le
-- statement:
--   The Amalgam Kernel Bound construction uses the corank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L99-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L99-L180

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AmalgamKernelBound
open Module

theorem PositivityTheory.Xgn.AmalgamKernelBound.corank_le {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : M →ₗ[ℤ] M) (hf : LinearMap.det f ≠ 0) :
    finrank k (LinearMap.ker (LinearMap.baseChange k f)) ≤
      padicValNat p (LinearMap.det f).natAbs := by sorry
