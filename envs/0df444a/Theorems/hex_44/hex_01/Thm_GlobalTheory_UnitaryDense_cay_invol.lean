-- Prove2me | Theorems.hex_44.hex_01.Thm_GlobalTheory_UnitaryDense_cay_invol
-- name    : GlobalTheory.UnitaryDense.cay_invol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:58.728118+00:00
-- url     : https://prove2.me/theorems/4401b324-ce35-50ac-9e10-ecfac54309ce
-- title:
--   Unitary Dense: cay invol
-- statement:
--   The Unitary Dense construction uses the cay invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ZariskiDenseRationalPointsDefiniteUnitaryCharZer.lean#L116-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ZariskiDenseRationalPointsDefiniteUnitaryCharZer.lean#L116-L148

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyTransformMemRationalUnitaryGroup
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryDense

theorem GlobalTheory.UnitaryDense.cay_invol : ∀ {K : Type} [Field K] [CharZero K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K), (1 + M).det ≠ 0 → (1 + (1 - M) * (1 + M)⁻¹).det ≠ 0 ∧ (1 - (1 - M) * (1 + M)⁻¹) * (1 + (1 - M) * (1 + M)⁻¹)⁻¹ = M := by sorry
