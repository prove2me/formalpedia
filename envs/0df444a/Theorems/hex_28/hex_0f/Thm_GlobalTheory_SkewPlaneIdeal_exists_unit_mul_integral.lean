-- Prove2me | Theorems.hex_28.hex_0f.Thm_GlobalTheory_SkewPlaneIdeal_exists_unit_mul_integral
-- name    : GlobalTheory.SkewPlaneIdeal.exists_unit_mul_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:05:46.831559+00:00
-- url     : https://prove2.me/theorems/280f2bea-f699-5562-bec2-bb9d3eb4d85c
-- title:
--   Skew Plane Ideal: exists unit mul integral
-- statement:
--   The Skew Plane Ideal construction uses the exists unit mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L18-L21

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal

theorem GlobalTheory.SkewPlaneIdeal.exists_unit_mul_integral : ∀ (K : Type) [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K))
    (T : Set K) (d : 𝓞 K), d ≠ 0 → (∀ t ∈ T, IsIntegral ℤ ((d : K) * t)) → (∀ t ∈ T, P.valuation K t ≤ 1) →
    ∃ s : 𝓞 K, P.valuation K (s : K) = 1 ∧ ∀ t ∈ T, IsIntegral ℤ ((s : K) * t) := by sorry
