-- Prove2me | Theorems.hex_3a.hex_94.Thm_GlobalTheory_T_quotient_weight_gap_bounds
-- name    : GlobalTheory.T.quotient_weight_gap_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:37:03.139279+00:00
-- url     : https://prove2.me/theorems/3a947e19-cd29-56e9-a0d7-946bf170fa9c
-- title:
--   T: quotient weight gap bounds
-- statement:
--   The T construction uses the quotient weight gap bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientWeightGapBoundsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientWeightGapBoundsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_b8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBounds
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBoundsStatement
import Theorems.hex_a4.hex_b3.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_shift
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c4.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_shift
import Theorems.hex_fe.hex_b0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_shift
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_80.hex_a5.Thm_GlobalTheory_FlagTan_IsDef_shift
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_MatchTerm_Cl_shift
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_UU_ShiftExp_shift
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_ZH_Shift_shift
import Theorems.hex_13.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_shift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_weight_gap_bounds : Size → Lifts fun Fm x _ ι p i PP _ => (i : ℕ) + 1 < (Fm.D x ι).R.m → ∀ u1, Quo p i PP u1 → 1 ≤ (dat p i).p ∧ 1 ≤ (dat p i).q ∧ (dat p i).p + (dat p i).q = (Fm.D x ι).R.r ∧ (∀ τ, Antitone (u1 τ)) ∧ (∀ τ (a b : Fin ((dat p i).p + (dat p i).q)), (a : ℕ) + 1 = (dat p i).p → (b : ℕ) = (dat p i).p → (nCol (dat p i) : ℤ) + 1 ≤ u1 τ a - u1 τ b) ∧ (∀ τ a, |(u1 τ a : ℝ)| ≤ 2 * (Fm.L x ι).sc.b) ∧ Dom (aOf p i u1) (nCol (dat p i)) ∧ LastPos (dat p i) (aOf p i u1) ∧ GOf p i u1 = wtOf (dat p i) (u1 + parWt (dat p i) (shift (dat p i) u1 (nCol (dat p i)))) ((nCol (dat p i) / 2 : ℕ) : ℤ) := by sorry
