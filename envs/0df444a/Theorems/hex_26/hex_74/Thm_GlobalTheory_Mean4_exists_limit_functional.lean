-- Prove2me | Theorems.hex_26.hex_74.Thm_GlobalTheory_Mean4_exists_limit_functional
-- name    : GlobalTheory.Mean4.exists_limit_functional
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:33.807544+00:00
-- url     : https://prove2.me/theorems/26743cee-ecdd-55ab-a078-c597adeb6465
-- title:
--   Mean4: exists limit functional
-- statement:
--   The Mean4 construction uses the exists limit functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyExistsOfCauchy.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyExistsOfCauchy.lean#L31-L61

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_42.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.exists_limit_functional {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (d : ℕ)
    (G : ℝ → (Pol ι N →ₗ[ℝ] ℝ))
    (hG : ∀ R (P : Pol ι N) (e : ℕ), e ≠ d → P.IsHomogeneous e → G R P = 0)
    (U : Set (ι × Fin N → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, ∃ L, Tendsto (fun R => G R (linRoot (fun τ i => x (τ, i)) ^ d)) atTop (𝓝 L)) :
    ∃ Φ : Pol ι N →ₗ[ℝ] ℝ, ∀ F, Tendsto (fun R => G R F) atTop (𝓝 (Φ F)) := by sorry
