-- Prove2me | Theorems.hex_20.hex_c7.Thm_GlobalTheory_Hk3_HoweG_sum_charSum_eq_card_filter
-- name    : GlobalTheory.Hk3.HoweG.sum_charSum_eq_card_filter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:14:50.904873+00:00
-- url     : https://prove2.me/theorems/20c7c77c-2716-5804-a27a-e6ded253fb6a
-- title:
--   Howe G: sum char Sum eq card filter
-- statement:
--   The Howe G construction uses the sum char Sum eq card filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassTranslateSumMemSpanSelfDualLatticeVacua.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassTranslateSumMemSpanSelfDualLatticeVacua.lean#L11-L50

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VacuumTranslateSumSelfDualLatticeFixedStatement
import Definitions.hex_cd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeOfIntegralGramMatrixStatement
import Definitions.hex_b3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGramClassRepsSelfDualLatticeGroupStatement
import Definitions.hex_51.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassTranslateSumMemSpanSelfDualLatticeVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG

theorem GlobalTheory.Hk3.HoweG.sum_charSum_eq_card_filter {B ι M : Type} [AddCommGroup B] [Fintype B] [AddCommGroup M] [Module ℂ M]
    (Y : Finset ι) (x : ι) (hx : x ∈ Y) (χ : B → ι → ℂ)
    (hmul : ∀ b b', ∀ y ∈ Y, χ (b + b') y = χ b y * χ b' y) (hne : ∀ b, ∀ y ∈ Y, χ b y ≠ 0) (v : ι → M)
    [DecidablePred (fun y => ∀ b, χ b y = χ b x)] :
    ∑ b, (χ b x)⁻¹ • ∑ y ∈ Y, χ b y • v y =
      (Fintype.card B : ℂ) • ∑ y ∈ Y.filter (fun y => ∀ b, χ b y = χ b x), v y := by sorry
