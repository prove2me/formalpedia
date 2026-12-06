-- Prove2me | Theorems.hex_0c.hex_43.Thm_GlobalTheory_FlagAnti_eq_formDeg_of_swap
-- name    : GlobalTheory.FlagAnti.eq_formDeg_of_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:57:23.828598+00:00
-- url     : https://prove2.me/theorems/0c435b4f-53b2-5472-a59b-2bdfdd0bba7c
-- title:
--   Flag Anti: eq form Deg of swap
-- statement:
--   The Flag Anti construction uses the eq form Deg of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L184-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L184-L198

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagAnti.eq_formDeg_of_swap (hh : Pol ι N →ₗ[ℝ] ℝ) (hHh : GlobalTheory.FlagZ.IsHh ι N hh) (τ : ι)
    (hswap : ∀ (σ : ι) (a b : Fin N), (b : ℕ) = a + 1 → ∀ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) →
      hh (pSum τ 2 * rename (swapAt σ a b) Q) - formDeg (bcForm τ * toForm (rename (swapAt σ a b) Q)) =
        -(hh (pSum τ 2 * Q) - formDeg (bcForm τ * toForm Q)))
    (Q : Pol ι N) : hh (pSum τ 2 * Q) = formDeg (bcForm τ * toForm Q) := by sorry
