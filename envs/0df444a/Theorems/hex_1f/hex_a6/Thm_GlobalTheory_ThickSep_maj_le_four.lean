-- Prove2me | Theorems.hex_1f.hex_a6.Thm_GlobalTheory_ThickSep_maj_le_four
-- name    : GlobalTheory.ThickSep.maj_le_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:09:18.010238+00:00
-- url     : https://prove2.me/theorems/1fa6aa21-d225-5e9a-b899-2f411e696d93
-- title:
--   Thick Sep: maj le four
-- statement:
--   The Thick Sep construction uses the maj le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepCongruenceElementSeparatesChartBallThickFram.lean#L141-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepCongruenceElementSeparatesChartBallThickFram.lean#L141-L156

import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_73.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantChartPointCentreFactorTwo
import Definitions.hex_f4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGroupElementsChartReturnLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_3e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepCongruenceElementSeparatesChartBallThickFram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_ChartMult_maj_le_four
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
noncomputable section
open GlobalTheory GlobalTheory.ThickSep
open ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates Module Submodule
open scoped ComplexConjugate Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ThickSep.maj_le_four (X : Data E r) {x : Frame X.Ψ r} (hx : ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x)
    {γ : GL (Fin r) E} (hγ : IsUStab X.Gm X.Λ γ) {z z' : V (nd X)}
    (hz : (r : ℝ) ^ 2 * ‖z‖ ≤ 1 / 100) (hz' : (r : ℝ) ^ 2 * ‖z'‖ ≤ 1 / 100)
    {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
    (heq : lact γ (cpt X x z) = rmul (cpt X x z') b) (τ : X.Ψ) (v : Fin r → E) :
    X.maj x τ (Data.emb τ.1 ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v)) ≤
      4 * X.maj x τ (Data.emb τ.1 v) := by sorry
