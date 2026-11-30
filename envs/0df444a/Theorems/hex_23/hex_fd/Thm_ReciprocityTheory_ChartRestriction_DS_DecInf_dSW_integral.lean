-- Prove2me | Theorems.hex_23.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_integral
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.dSW_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:26.736143+00:00
-- url     : https://prove2.me/theorems/23fdba71-2d8d-5117-8150-3c34458bbf87
-- title:
--   Dec Inf: d SW integral
-- statement:
--   The Dec Inf construction uses the d SW integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L83-L101

import Definitions.hex_b8.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ContinuousDSWOrbit
import Definitions.hex_9b.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FinAlgSepKG
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.dSW_integral (hσ : IsURepOn (UJset ε) σ)
    (hsep : ∀ z : H, (∀ y, IsSmoothVecU ε σ y → inner ℂ y z = 0) → z = 0)
    {w : List (Matrix (Fin n) (Fin n) ℂ)} (hw : ∀ X ∈ w, inG ε X) {u : H} (hu : IsSmoothVecU ε σ u)
    (α : C(S7.KG ε, ℂ)) (hx : IsSmoothVecU ε σ (∫ k, α k • σ (S7.toMK k) u ∂(S7.muK ε))) :
    dSW σ w (∫ k, α k • σ (S7.toMK k) u ∂(S7.muK ε)) =
      ∫ k, α k • dSW σ w (σ (S7.toMK k) u) ∂(S7.muK ε) := by sorry
