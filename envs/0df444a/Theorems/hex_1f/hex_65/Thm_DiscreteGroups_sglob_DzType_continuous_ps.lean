-- Prove2me | Theorems.hex_1f.hex_65.Thm_DiscreteGroups_sglob_DzType_continuous_ps
-- name    : DiscreteGroups.sglob.DzType.continuous_ps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:39.572892+00:00
-- url     : https://prove2.me/theorems/1f65e9f1-a743-51b8-921a-20e8a23143ef
-- title:
--   Dz Type: continuous ps
-- statement:
--   The Dz Type construction uses the continuous ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenFun.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenFun.lean#L17-L33

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.continuous_ps (f : PS k m) : Continuous f.1.1 := by sorry
