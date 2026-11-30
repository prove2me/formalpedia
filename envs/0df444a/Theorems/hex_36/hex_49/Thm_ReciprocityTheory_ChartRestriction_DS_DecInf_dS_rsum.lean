-- Prove2me | Theorems.hex_36.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_dS_rsum
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.dS_rsum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:57:20.579937+00:00
-- url     : https://prove2.me/theorems/364940ca-b287-5368-94cd-6ca5aa31f9c0
-- title:
--   Dec Inf: d S rsum
-- statement:
--   The Dec Inf construction uses the d S rsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/ContinuousDSWOrbit.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/ContinuousDSWOrbit.lean#L26-L35

import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
import Definitions.hex_43.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IdThmA
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_b8.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ContinuousDSWOrbit
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS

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
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.dS_rsum (hσ : IsURepOn (UJset ε) σ) {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i ∈ s, inG ε (X i)) {v : H} (hv : IsSmoothVecU ε σ v) :
    dS σ (∑ i ∈ s, (r i : ℂ) • X i) v = ∑ i ∈ s, (r i : ℂ) • dS σ (X i) v := by sorry
