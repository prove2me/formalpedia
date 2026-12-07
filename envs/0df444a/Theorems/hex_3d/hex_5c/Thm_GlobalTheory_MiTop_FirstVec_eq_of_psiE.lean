-- Prove2me | Theorems.hex_3d.hex_5c.Thm_GlobalTheory_MiTop_FirstVec_eq_of_psiE
-- name    : GlobalTheory.MiTop.FirstVec.eq_of_psiE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:54:35.958297+00:00
-- url     : https://prove2.me/theorems/3d5ceda2-c666-507c-bf6b-a90a2f401d05
-- title:
--   First Vec: eq of psi E
-- statement:
--   The First Vec construction uses the eq of psi E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L100-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L100-L117

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MiTop.FirstVec.eq_of_psiE (hψ : ∃ s, psiE ψ s ≠ 1) {x y : AE D} (hx : x ∈ (incA D).range) (hy : y ∈ (incA D).range)
    (h : ∀ s, psiE ψ (s * x) = psiE ψ (s * y)) : x = y := by sorry
