-- Prove2me | Theorems.hex_34.hex_40.Thm_GlobalTheory_Shares_BasisVals_span_top_iff
-- name    : GlobalTheory.Shares.BasisVals.span_top_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:05.551137+00:00
-- url     : https://prove2.me/theorems/3440c2ce-476b-5410-97ba-63b96e2b1226
-- title:
--   Basis Vals: span top iff
-- statement:
--   The Basis Vals construction uses the span top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InBasisIffPointValuesLinearIndependentSpan.lean#L273-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InBasisIffPointValuesLinearIndependentSpan.lean#L273-L301

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (R : Rdg X)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)

theorem GlobalTheory.Shares.BasisVals.span_top_iff (u : WeightFamilies.Wt D j) {n : ℕ} (θ : Fin n → B.Cusp j u) :
    Submodule.span (Kp X la N)
      (Set.range fun i => rho0 X la w u ⟨emb X la N (X.inc u (θ i)), emb_mem_Vw X la N u _⟩) = ⊤ ↔
    ∀ (k : ℕ) (F : B.Cusp j (addL u wL k)), ∃ (m : ℕ) (c : Fin n → Kp X la N), sec X la w 0 ^ (m + 1) *
      (emb X la N (X.inc _ F) - sec X la w 0 ^ k * ∑ i, c i • emb X la N (X.inc u (θ i))) ∈
        Mon X la w u 1 (k + m) := by sorry
