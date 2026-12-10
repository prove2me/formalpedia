-- Prove2me | Theorems.hex_10.hex_2e.Thm_GlobalTheory_LocSW_Lin_isLocallyConstant_linOm
-- name    : GlobalTheory.LocSW.Lin.isLocallyConstant_linOm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:10:05.933675+00:00
-- url     : https://prove2.me/theorems/102e84c9-ce5f-5de3-a491-0c0d3ecc52fe
-- title:
--   Lin: is Locally Constant lin Om
-- statement:
--   The Lin construction uses the is Locally Constant lin Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L175-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L175-L194

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_HypPair_isLocallyConstant_linOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} {ψ : AddChar k ℂ}

theorem GlobalTheory.LocSW.Lin.isLocallyConstant_linOm [TopologicalSpace A] [IsModuleTopology k A] (hq : IsQuad c δ)
    (e : (β → A) ≃ₗ[k] (κ → k)) {φ : (κ → k) → ℂ} (hφ : φ ∈ SB (κ → k)) :
    IsLocallyConstant fun h : UG c JB => linOm c JB e h φ := by sorry
