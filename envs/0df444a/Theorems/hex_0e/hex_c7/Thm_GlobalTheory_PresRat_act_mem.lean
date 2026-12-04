-- Prove2me | Theorems.hex_0e.hex_c7.Thm_GlobalTheory_PresRat_act_mem
-- name    : GlobalTheory.PresRat.act_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:24:38.697046+00:00
-- url     : https://prove2.me/theorems/0ec79bea-1d6c-5ba2-a4e7-762e125b4ba7
-- title:
--   Pres Rat: act mem
-- statement:
--   The Pres Rat construction uses the act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCmComplexOfPow.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCmComplexOfPow.lean#L70-L89

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PresRat
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K]
  [NumberField K] [StarRing K] {ι : Γ →* G} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W}
  {J : Subgroup G} {χ : J →* ℂˣ} (P : ClassPres ι S σ ρ J χ)

theorem GlobalTheory.PresRat.act_mem (hσ : ∀ a : K, σ (star a) = starRingEnd ℂ (σ a)) (hχ : ∀ k, ∃ n : ℕ, 0 < n ∧ χ k ^ n = 1)
    (hρ : ∀ γ j, ∃ c : S.ιV → K, (∀ i, c i ∈ cmMax K) ∧ ρ γ (P.coef (S.bV j)) = ∑ i, σ (c i) • P.coef (S.bV i))
    (k : J) (γ : Γ) (x : S.V) (hx : ∀ i, S.bV.repr x i ∈ cmMax K) (i : S.ιV) :
    (PresBasic.bW P).repr ((χ k : ℂ) • ρ γ (P.coef x)) i ∈ cmComplex := by sorry
