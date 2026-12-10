-- Prove2me | Theorems.hex_48.hex_b1.Thm_GlobalTheory_LocSW_Lin_linOm_impl
-- name    : GlobalTheory.LocSW.Lin.linOm_impl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:15:45.477325+00:00
-- url     : https://prove2.me/theorems/48b15f57-f04c-56cc-8359-426f3832fca2
-- title:
--   Lin: lin Om impl
-- statement:
--   The Lin construction uses the lin Om impl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L140-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L140-L154

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_78.hex_28.Thm_GlobalTheory_HypPair_linOm_impl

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
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
omit [Fintype κ] [Invertible (2 : k)]

theorem GlobalTheory.LocSW.Lin.linOm_impl [Fintype κ] [Invertible (2 : k)] (ψ : AddChar k ℂ) (e : (β → A) ≃ₗ[k] (κ → k))
    (co : Darboux (WeilM.symp c (-1) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) A) JB) κ)
    (hco : ∀ x, (co.e x).1 = e (x 0) ∧ ∀ u, e u ⬝ᵥ (co.e x).2 = trB c JB u (x 1))
    (h : UG c JB) (w : Matrix (Fin 2) β A) (φ : (κ → k) → ℂ) :
    linOm c JB e h (co.rho ψ w φ) = co.rho ψ (actB c h w) (linOm c JB e h φ) := by sorry
