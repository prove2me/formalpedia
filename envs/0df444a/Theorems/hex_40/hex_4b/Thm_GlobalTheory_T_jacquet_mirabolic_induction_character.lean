-- Prove2me | Theorems.hex_40.hex_4b.Thm_GlobalTheory_T_jacquet_mirabolic_induction_character
-- name    : GlobalTheory.T.jacquet_mirabolic_induction_character
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:37:38.552684+00:00
-- url     : https://prove2.me/theorems/404b76c8-c009-58db-a13a-09b023b1b6af
-- title:
--   T: jacquet mirabolic induction character
-- statement:
--   The T construction uses the jacquet mirabolic induction character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacterStatement.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacterStatement.lean#L9-L21

import Mathlib
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacter
import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ac.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacterStatement
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_mirabolic_induction_character : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.GeometricLemmaFiltration → ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : Fin 1 ⊕ m ≃ n) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ (GL m k) Y),
    IsSmooth τ → ∀ (ξ : kˣ →* ℂˣ), IsSmoothChar ξ → ∀ (ϖ : kˣ),
    (∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : Fin 1 ⊕ m' ≃ m), ∃ q : Polynomial ℂ,
      q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' τ (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q = 0) →
    ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e (ind₂ e (extTensor (detRep (Fin 1) ξ) τ)))),
      Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∃ t₀ : Fin N,
        Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (detRep (Fin 1) ξ) τ)) ∧
        ∀ t, t ≠ t₀ → ∃ q : Polynomial ℂ, q.eval (ξ ϖ : ℂ) ≠ 0 ∧ ∀ w ∈ (S t.succ).toSubmodule,
          Polynomial.aeval (jac₂ e (ind₂ e (extTensor (detRep (Fin 1) ξ) τ))
            (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q w ∈ (S t.castSucc).toSubmodule := by sorry
