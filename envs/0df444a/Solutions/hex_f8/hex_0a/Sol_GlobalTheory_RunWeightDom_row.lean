-- Prove2me | solution 1 for GlobalTheory.RunWeightDom.row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:44:46.836328+00:00
-- url     : https://prove2.me/submissions/21b6a8bc-bbdf-4488-9542-c737d62ea5bd

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaWeightData
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Theorems.hex_8a.hex_a4.Thm_GlobalTheory_RunWeightDom_lt_of_succ_lt
import Theorems.hex_6f.hex_5d.Thm_GlobalTheory_RunWeightDom_le_of_succ_lt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open GlobalTheory GlobalTheory.RunWeightDom
namespace GlobalTheory.RunWeightDom
theorem _root_.solution {r p q : ℕ} (hpq : p + q = r) (T Dm nL nF : ℤ) (hnL : 0 ≤ nL) (hnF : 0 ≤ nF)
    (LP LM FP FM : ℕ → ℤ) (L F : Fin r → ℤ) (hT : 0 ≤ T)
    (hL : ∀ a : Fin r, L a = if q ≤ (a : ℕ) then LP (a - q) + nL else -LM (q - 1 - a) - nL)
    (hF : ∀ a : Fin r, F a = if q ≤ (a : ℕ) then FP (a - q) + nF else -FM (q - 1 - a) - nF)
    (p1 : ∀ i, i + 1 < p → LP (i + 1) < LP i)
    (p2 : ∀ i, i + 1 < p → FP (i + 1) - 2 + (Dm + 2) * (LP i - LP (i + 1)) ≤ FP i)
    (p3 : 19 * T ≤ 10 * LP (p - 1)) (p4 : (Dm + 2) * LP (p - 1) + ((Dm + 2) * (2 * nL) + 2 * r) ≤ FP (p - 1))
    (m1 : ∀ i, i + 1 < q → LM (i + 1) < LM i)
    (m2 : ∀ i, i + 1 < q → FM (i + 1) - 2 + (Dm + 2) * (LM i - LM (i + 1)) ≤ FM i)
    (m3 : 19 * T ≤ 10 * LM (q - 1)) (m4 : (Dm + 2) * LM (q - 1) + 0 ≤ FM (q - 1)) :
    (∀ i j : Fin r, i < j → (j : ℕ) < q → L j < L i) ∧
    (∀ i j : Fin r, q ≤ (i : ℕ) → i < j → L j < L i) ∧
    (∀ a b : Fin r, (b : ℕ) = a + 1 → (b : ℕ) ≠ q →
      F b - (2 * (b : ℤ) - ((r : ℤ) - 1)) - Dm * L b + 2 * (L a - L b) ≤
        F a - (2 * (a : ℤ) - ((r : ℤ) - 1)) - Dm * L a) ∧
    (∀ a b : Fin r, (a : ℕ) < q → q ≤ (b : ℕ) → 19 * T ≤ 10 * (L b - L a)) ∧
    (∀ a b : Fin r, (a : ℕ) = 0 → (b : ℕ) = r - 1 → 0 < p → 0 < q →
      2 * (L b - L a) ≤ F b - (2 * (b : ℤ) - ((r : ℤ) - 1)) - Dm * L b -
        (F a - (2 * (a : ℤ) - ((r : ℤ) - 1)) - Dm * L a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hjq
    have hij' : (i : ℕ) < j := hij
    have hi' : ¬ q ≤ (i : ℕ) := by omega
    have hj' : ¬ q ≤ (j : ℕ) := by omega
    rw [hL i, hL j, if_neg hi', if_neg hj']
    have key := lt_of_succ_lt m1 (q - 1 - j) (q - 1 - i) (by omega) (by omega)
    linarith
  · intro i j hqi hij
    have hij' : (i : ℕ) < j := hij
    have hj' : q ≤ (j : ℕ) := by omega
    have hjr := j.isLt
    rw [hL i, hL j, if_pos hqi, if_pos hj']
    have key := lt_of_succ_lt p1 (i - q) (j - q) (by omega) (by omega)
    linarith
  · intro a b hb hbq
    have hbr := b.isLt
    have hbz : ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + 1 := by rw [hb]; push_cast; ring
    by_cases ha : q ≤ (a : ℕ)
    · have hb' : q ≤ (b : ℕ) := by omega
      rw [hL a, hL b, hF a, hF b, if_pos ha, if_pos ha, if_pos hb', if_pos hb']
      have hi : (b : ℕ) - q = (a : ℕ) - q + 1 := by omega
      rw [hi]
      have key := p2 ((a : ℕ) - q) (by omega)
      rw [hbz]
      linarith
    · have hb' : ¬ q ≤ (b : ℕ) := by omega
      rw [hL a, hL b, hF a, hF b, if_neg ha, if_neg ha, if_neg hb', if_neg hb']
      have hi : q - 1 - (a : ℕ) = q - 1 - (b : ℕ) + 1 := by omega
      rw [hi]
      have key := m2 (q - 1 - (b : ℕ)) (by omega)
      rw [hbz]
      linarith
  · intro a b ha hb
    have hbr := b.isLt
    have ha' : ¬ q ≤ (a : ℕ) := by omega
    rw [hL a, hL b, if_neg ha', if_pos hb]
    have h1 := le_of_succ_lt p1 ((b : ℕ) - q) (by omega)
    have h2 := le_of_succ_lt m1 (q - 1 - (a : ℕ)) (by omega)
    linarith
  · intro a b ha hb hp hq
    have ha' : ¬ q ≤ (a : ℕ) := by omega
    have hb' : q ≤ (b : ℕ) := by omega
    rw [hL a, hL b, hF a, hF b, if_neg ha', if_neg ha', if_pos hb', if_pos hb']
    have e1 : q - 1 - (a : ℕ) = q - 1 := by omega
    have e2 : (b : ℕ) - q = p - 1 := by omega
    have e3 : ((b : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [hb]; have : 1 ≤ r := by omega
      push_cast [this]; ring
    have e4 : ((a : ℕ) : ℤ) = 0 := by rw [ha]; rfl
    rw [e1, e2, e3, e4]
    linarith
end GlobalTheory.RunWeightDom
