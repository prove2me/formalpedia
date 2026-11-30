-- Prove2me | Theorems.hex_3c.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_coef_dec_of_isDS
-- name    : ReciprocityTheory.ChartRestriction.DS.coef_dec_of_isDS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:45.897166+00:00
-- url     : https://prove2.me/theorems/3c7e09d9-ea0f-5b02-98e4-e5d8a163502e
-- title:
--   DS: coef dec of is DS
-- statement:
--   The DS construction uses the coef dec of is DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefDec.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefDec.lean#L26-L55

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : Fin n → Bool} {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.coef_dec_of_isDS [CompleteSpace H] (hDS : Formalism.MainNotions.S.IsDS ε lam σ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    {h : ℝ} (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hq : 1 ≤ S7.q0 ε) (h8 : 8 * (n : ℝ) * S7.q0 ε < h)
    (hstd : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) {w : H} (hw : Formalism.MainNotions.S.IsLowUnit ε lam σ w)
    (k : S7.KG ε) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) :
    ‖⟪w, σ (S7.toMK k * NormedSpace.exp X) w⟫_ℂ‖ ≤
      Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) := by sorry
