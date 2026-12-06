-- Prove2me | Theorems.hex_16.hex_87.Thm_P2M_GlobalTheory_Shares_Low_eval__smul_of_isHomogeneous_b712864fd8a5
-- name    : P2M_GlobalTheory_Shares_Low_eval__smul_of_isHomogeneous_b712864fd8a5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:41.703018+00:00
-- url     : https://prove2.me/theorems/16871b5c-7a6b-5849-addd-5f615f5771d9
-- title:
--   P2 M Global Theory Shares Low eval  smul of is Homogeneous b712864fd8a5: P2 M Global Theory Shares Low eval  smul of is Homogeneous b712864fd8a5
-- statement:
--   The P2 M Global Theory Shares Low eval  smul of is Homogeneous b712864fd8a5 construction uses the P2 M Global Theory Shares Low eval  smul of is Homogeneous b712864fd8a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsNotSmallWhereCombinationsVanish.lean#L20-L28

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
variable {K : Type} [Field K] (σ : K →+* ℂ)

theorem P2M_GlobalTheory_Shares_Low_eval__smul_of_isHomogeneous_b712864fd8a5 {ι : Type} {F : MvPolynomial ι K} {e : ℕ} (hF : F.IsHomogeneous e)
    (x : ι → ℂ) (c : ℂ) : eval₂ σ (fun j => c * x j) F = c ^ e * eval₂ σ x F := by sorry

alias «GlobalTheory».«Shares».«Low».«eval₂_smul_of_isHomogeneous» := P2M_GlobalTheory_Shares_Low_eval__smul_of_isHomogeneous_b712864fd8a5
