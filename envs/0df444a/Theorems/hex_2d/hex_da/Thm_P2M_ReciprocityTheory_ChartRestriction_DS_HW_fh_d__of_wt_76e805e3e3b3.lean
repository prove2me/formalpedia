-- Prove2me | Theorems.hex_2d.hex_da.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_fh_d__of_wt_76e805e3e3b3
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HW_fh_d__of_wt_76e805e3e3b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:09.160523+00:00
-- url     : https://prove2.me/theorems/2ddacf84-4096-53ec-bb6e-92e840edd246
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HW fh d  of wt 76e805e3e3b3: P2 M Reciprocity Theory Chart Restriction DS HW fh d  of wt 76e805e3e3b3
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HW fh d  of wt 76e805e3e3b3 construction uses the P2 M Reciprocity Theory Chart Restriction DS HW fh d  of wt 76e805e3e3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L186-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L186-L237

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder hσ

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HW_fh_d__of_wt_76e805e3e3b3 {μ : Fin k → ℝ} {v : H}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (fun _ : Fin k => true)) σ μ v) (a : Fin k) :
    dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HW».«fh_dτ_of_wt» := P2M_ReciprocityTheory_ChartRestriction_DS_HW_fh_d__of_wt_76e805e3e3b3
