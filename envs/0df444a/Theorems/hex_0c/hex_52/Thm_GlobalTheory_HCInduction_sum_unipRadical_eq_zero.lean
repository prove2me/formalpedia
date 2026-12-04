-- Prove2me | Theorems.hex_0c.hex_52.Thm_GlobalTheory_HCInduction_sum_unipRadical_eq_zero
-- name    : GlobalTheory.HCInduction.sum_unipRadical_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:17.698456+00:00
-- url     : https://prove2.me/theorems/0c52aed8-1f3a-522e-be38-9f1e071221cc
-- title:
--   HCInduction: sum unip Radical eq zero
-- statement:
--   The HCInduction construction uses the sum unip Radical eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionCuspidalParabolicProduct.lean#L40-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionCuspidalParabolicProduct.lean#L40-L88

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_69.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_FrobeniusSumFormula
import Definitions.hex_a2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionCuspidalParabolicProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES
noncomputable section
open GlobalTheory GlobalTheory.HCInduction
open Formalism.L2.DIV GlobalTheory.BI
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}

theorem GlobalTheory.HCInduction.sum_unipRadical_eq_zero (b : Fin r → Fin s) (c : Fin s) (τ : FDRep ℂ (GL {i // b i = c} K))
    (hτ : IsCuspidal K τ) (c' : Fin (Fintype.card {i // b i = c}) → ℕ) (hc' : ∃ i j, c' i ≠ c' j) :
    ∑ᶠ u : GlobalTheory.FiniteGL.unipRadical K c', LinearMap.trace ℂ τ (τ.ρ (blockGL b c u)) = 0 := by sorry
