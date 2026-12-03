-- Prove2me | Theorems.hex_0f.hex_67.Thm_LeanNeuro_Emulation_ExactEmulation_indistinguishable_iff
-- name    : LeanNeuro.Emulation.ExactEmulation.indistinguishable_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:15.377663+00:00
-- url     : https://prove2.me/theorems/0f6763fc-3038-51e7-a15f-16093c8fdf72
-- title:
--   Exact emulation preserves and reflects observational equivalence
-- statement:
--   Let $E$ encode source states into target states. Assume it commutes with one input update and preserves the selected observations. Two states are observationally equivalent if their complete traces agree for every common finite input word. Then
--
--   $$E(x)\sim_{\mathrm{target}}E(y)\quad\Longleftrightarrow\quad x\sim_{\mathrm{source}}y.$$
--
--   No injectivity on hidden states is assumed. The equivalence describes exactly what state distinctions the chosen observation can preserve.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro/Emulation/Exact.lean#L96-L99

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuro.Emulation.ExactEmulation
open LeanNeuro.Dynamics
universe u₁ u₃ v w
variable {SourceState : Type u₁} {TargetState : Type u₃} {Input : Type v} {Output : Type w}
variable {source : DiscreteSystem SourceState Input Output} {target : DiscreteSystem TargetState Input Output}

theorem indistinguishable_iff (emulation : ExactEmulation source target)
    (left right : SourceState) :
    target.Indistinguishable (emulation.encode left) (emulation.encode right) ↔
      source.Indistinguishable left right := by sorry
end LeanNeuro.Emulation.ExactEmulation
