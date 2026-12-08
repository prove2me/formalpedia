-- Prove2me | Theorems.hex_07.hex_71.Thm_GlobalTheory_T_invariant_form_full_rank_box_vanishes
-- name    : GlobalTheory.T.invariant_form_full_rank_box_vanishes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:23:31.41012+00:00
-- url     : https://prove2.me/theorems/07719140-3014-5ac4-884a-6146e14a6756
-- title:
--   T: invariant form full rank box vanishes
-- statement:
--   The T construction uses the invariant form full rank box vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishesStatement.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishesStatement.lean#L11-L21

import Mathlib
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBoxVanishes
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBoxVanishesStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invariant_form_full_rank_box_vanishes : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n ρ d : ℕ) (T : Type) [Fintype T] [DecidableEq T] (ν : kˣ →* ℂˣ) (ϖ : kˣ), n < d → ρ < n → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν → (∀ m : ℕ, 0 < m → ∀ r : ℝ, ((ν ϖ : ℂ)) ^ m ≠ (r : ℂ)) →
    ∀ Bf : fullRk k n d →ₗ[ℂ] SB (Matrix (Fin ρ ⊕ T) (Fin d) k) →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' : fullRk k n d) (Ψ₂ : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)), Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ (Ψ₁ Ψ₁' : fullRk k n d) (Ψ₂ Ψ₂' : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      (∀ (Ψ₁ : fullRk k n d) (Ψ₂ : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        (∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, Y.rank ≤ ρ → Ψ₂.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) →
      ∀ (τ : Fin ρ → Fin d) (Ψ₁ : fullRk k n d) (f : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        (∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, f.1 Y ≠ 0 → (Y.submatrix Sum.inl τ).det ≠ 0) → Bf Ψ₁ f = 0 := by sorry
