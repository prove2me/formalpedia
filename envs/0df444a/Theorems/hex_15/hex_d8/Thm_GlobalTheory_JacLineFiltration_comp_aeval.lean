-- Prove2me | Theorems.hex_15.hex_d8.Thm_GlobalTheory_JacLineFiltration_comp_aeval
-- name    : GlobalTheory.JacLineFiltration.comp_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:11:05.354962+00:00
-- url     : https://prove2.me/theorems/15d8f493-b954-5743-a2b3-dcbf79eef69f
-- title:
--   Jac Line Filtration: comp aeval
-- statement:
--   The Jac Line Filtration construction uses the comp aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L31-L39

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirstStatement
import Definitions.hex_b4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPolynomialScalarEval
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.JacLineFiltration

theorem GlobalTheory.JacLineFiltration.comp_aeval {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (A : Module.End R M) (B : Module.End R N) (h : φ ∘ₗ A = B ∘ₗ φ)
    (q : Polynomial R) : φ ∘ₗ Polynomial.aeval A q = Polynomial.aeval B q ∘ₗ φ := by sorry
