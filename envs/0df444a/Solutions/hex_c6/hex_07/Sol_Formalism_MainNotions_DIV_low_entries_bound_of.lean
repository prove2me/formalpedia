-- Prove2me | solution 1 for Formalism.MainNotions.DIV.low_entries_bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:49.328805+00:00
-- url     : https://prove2.me/submissions/40f172c5-ad5e-4fae-b2fd-335532c6ffee

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_DIV_kapW_big
import Theorems.hex_dd.hex_ce.Thm_Formalism_MainNotions_DIV_kapW_small
import Theorems.hex_03.hex_c6.Thm_Formalism_MainNotions_DIV_r_cast
import Theorems.hex_26.hex_e7.Thm_Formalism_MainNotions_DIV_sgR_be
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
namespace Formalism.MainNotions.DIV
theorem _root_.solution (Cn : ℝ) (hCn : 1 ≤ Cn) (τ : D.what₂.Tau) (i : Fin D.R.r) (hi : D.R.k - 1 ≤ i.1) :
    |(DV.kapW D j τ i : ℝ)| ≤ L.etaSz + L.Sc + Cn * ((D.R.r : ℝ) + D.R.t) := by
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  have hk := D.R.m_add_three_le_k
  obtain ⟨a1, a2⟩ := abs_le.1 (sgR_be D L j h1 h2 τ i.1 hi i.2)
  have c1 : (D.R.k : ℝ) ≤ (i.1 : ℝ) + 1 := by exact_mod_cast (by omega : D.R.k ≤ i.1 + 1)
  have c2 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have c3 : (j : ℝ) ≤ D.R.m := by exact_mod_cast h2
  have c5 : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  have c6 : (i.1 : ℝ) + 2 ≤ (D.R.k : ℝ) + D.R.m := by
    exact_mod_cast (by have := i.2; omega : i.1 + 2 ≤ D.R.k + D.R.m)
  have c7 : (5 : ℝ) ≤ D.R.k := by
    exact_mod_cast (by have := D.R.two_le_m; omega : 5 ≤ D.R.k)
  have hS := L.Sc_pos
  have hX : (D.R.r : ℝ) + D.R.t ≤ Cn * ((D.R.r : ℝ) + D.R.t) :=
    le_mul_of_one_le_left (by positivity) hCn
  rw [r_cast] at hX ⊢
  by_cases hb : i.1 < (D.R.sigW j).1
  · rw [kapW_big D hK j h1 h2 τ i hb, abs_le]
    have c8 : (i.1 : ℝ) + 2 ≤ (D.R.k : ℝ) + j := by exact_mod_cast (by omega : i.1 + 2 ≤ D.R.k + j)
    constructor <;> linarith
  · rw [kapW_small D hK j h1 h2 τ i (by omega), abs_le]
    have c8 : (D.R.k : ℝ) + j ≤ (i.1 : ℝ) + 1 := by exact_mod_cast (by omega : D.R.k + j ≤ i.1 + 1)
    constructor <;> linarith
end Formalism.MainNotions.DIV
