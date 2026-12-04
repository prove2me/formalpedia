-- Prove2me | Theorems.hex_08.hex_7e.Thm_PositivityTheory_KCo_sum_aug
-- name    : PositivityTheory.KCo.sum_aug
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:34.747303+00:00
-- url     : https://prove2.me/theorems/087eb2bf-4894-58bc-bd07-2d3d13113648
-- title:
--   KCo: sum aug
-- statement:
--   The KCo construction uses the sum aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L171-L183

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}

theorem PositivityTheory.KCo.sum_aug (hi : i ∉ S) (ν α : kˣ →* ℂˣ) {Q : Type} [Fintype Q] (a : Q → S → k) {Φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) :
    (fun Y => ∑ q, Φ (mv S i 1 (a q) Y)) ∈ SB (Matrix (Fin n) (Fin d) k) ∧
      (fun Y => ∑ q, Φ (mv S i 1 (a q) Y)) - (Fintype.card Q : ℂ) • Φ ∈ aug n d ν α := by sorry
