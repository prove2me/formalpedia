-- Prove2me | Theorems.hex_45.hex_da.Thm_GlobalTheory_T_jacquet_polynomial_scalar_eval
-- name    : GlobalTheory.T.jacquet_polynomial_scalar_eval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:43.289552+00:00
-- url     : https://prove2.me/theorems/45da503c-47b8-5c62-a3b5-3f04cf98a10f
-- title:
--   T: jacquet polynomial scalar eval
-- statement:
--   The T construction uses the jacquet polynomial scalar eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPolynomialScalarEval.lean#L283-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPolynomialScalarEval.lean#L283-L298

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPolynomialScalarEval
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
open GlobalTheory.T.ScalarParabolicLeviProjection

theorem GlobalTheory.T.jacquet_polynomial_scalar_eval : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {m : Type} [Fintype m] [DecidableEq m] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (GL m k) Y) (ξ : kˣ →* ℂˣ) (ϖ : kˣ),
    (∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : Fin 1 ⊕ m' ≃ m), ∃ q : Polynomial ℂ,
      q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' τ (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q = 0) →
    ∀ b : SizeMatrix (Two (Fin 1) m) (Two (Fin 1) m), b.1 false false = 0 →
    ∃ (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin 1) m i) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Two (Fin 1) m j)
      (q : Polynomial ℂ), q.eval (ξ ϖ : ℂ) ≠ 0 ∧
      Polynomial.aeval (cellFunctor f g ((extTensor (detRep (Fin 1) ξ) τ).comp
        (leviTwo k (Fin 1) m).symm.toMonoidHom) (leviTwo k (Fin 1) m (GeneralLinearGroup.scalar (Fin 1) ϖ, 1))) q = 0 := by sorry
