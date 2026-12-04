-- Prove2me | Theorems.hex_33.hex_0f.Thm_GlobalTheory_MomT_CosetSum_size
-- name    : GlobalTheory.MomT.CosetSum.size
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:20:56.289518+00:00
-- url     : https://prove2.me/theorems/330f5454-fc82-5097-a19a-222c9e48c85a
-- title:
--   Coset Sum: size
-- statement:
--   The Coset Sum construction uses the size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L168-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L168-L214

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.MomT.CosetSum.size (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (κ ζ : ℂ) (F n j k u : ℕ) (hκ : κ ∈ TaylorLogMetric.Qbar) (hκ' : ‖TaylorLogMetric.lamC lam κ‖ ^ 2 ≤ (p : ℝ) ^ F)
    (hζ : ζ ∈ TaylorLogMetric.Qbar) (hζ' : ‖TaylorLogMetric.lamC lam ζ‖ = 1) (hn : n ≠ 0) (hk : k ∣ p ^ F) (hu : ¬ p ∣ u) (hd : n ∣ u * (j * k)) :
    (n : ℂ)⁻¹ * j * (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * κ) * ζ ∈ TaylorLogMetric.Qbar ∧
    ‖TaylorLogMetric.lamC lam ((n : ℂ)⁻¹ * j * (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * κ) * ζ)‖ ≤ ‖((p : ℂ_[p]) ^ F)⁻¹‖ := by sorry
