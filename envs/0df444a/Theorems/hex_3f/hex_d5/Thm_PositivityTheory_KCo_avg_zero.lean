-- Prove2me | Theorems.hex_3f.hex_d5.Thm_PositivityTheory_KCo_avg_zero
-- name    : PositivityTheory.KCo.avg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:10.793092+00:00
-- url     : https://prove2.me/theorems/3fd592c6-aaae-5da3-a0d3-58318a1a68d4
-- title:
--   KCo: avg zero
-- statement:
--   The KCo construction uses the avg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L29-L37

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {A : Type} [AddCommGroup A] (L₀ L : AddSubgroup A) [Fintype (L ⧸ L₀.addSubgroupOf L)] {f : A → ℂ}

theorem PositivityTheory.KCo.avg_zero (hf : ∀ a ∈ L₀, ∀ b, f (b + a) = f b) (h0 : ∀ b ∉ L₀, f b = 0) :
    ∑ q : L ⧸ L₀.addSubgroupOf L, f (0 + (q.out : L)) = f 0 := by sorry
