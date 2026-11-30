-- Prove2me | Theorems.hex_0c.hex_d2.Thm_GlobalTheory_OrbitUnfold_stabilizer_inf_centralizer_infinite
-- name    : GlobalTheory.OrbitUnfold.stabilizer_inf_centralizer_infinite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:04.845299+00:00
-- url     : https://prove2.me/theorems/0cd2305a-901d-53f6-ae2e-1bac7c54ebac
-- title:
--   Orbit Unfold: stabilizer inf centralizer infinite
-- statement:
--   The Orbit Unfold construction uses the stabilizer inf centralizer infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L98-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L98-L134

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]

theorem GlobalTheory.OrbitUnfold.stabilizer_inf_centralizer_infinite (F : Y → Γ → ℂ)
    (hF : ∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ) (y : Y)
    (hs : (Function.support (F y)).Finite) (c : Γ) (hc : F y c ≠ 0)
    (hinf : (stabilizer Γ y : Set Γ).Infinite) :
    ((stabilizer Γ y ⊓ Subgroup.centralizer {c} : Subgroup Γ) : Set Γ).Infinite := by sorry
