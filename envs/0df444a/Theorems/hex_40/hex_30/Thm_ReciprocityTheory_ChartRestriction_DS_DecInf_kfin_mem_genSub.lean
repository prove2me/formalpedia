-- Prove2me | Theorems.hex_40.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_kfin_mem_genSub
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.kfin_mem_genSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:05.18882+00:00
-- url     : https://prove2.me/theorems/40307062-2d4a-5965-b7f7-1f58789abda9
-- title:
--   Dec Inf: kfin mem gen Sub
-- statement:
--   The Dec Inf construction uses the kfin mem gen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KFiniteVectorsInGeneratedSubmodule.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KFiniteVectorsInGeneratedSubmodule.lean#L12-L21

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_68.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KFiniteVectorsInGeneratedSubmodule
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.kfin_mem_genSub {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
    (hlam : S7.IsHCParam lam) (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (x : Hlam ε Ψ v₀) (hx : Formalism.MainNotions.S.IsKFin ε (sigLam ε Ψ v₀) x) :
    ∃ y ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), ((y : smD ε (rreg ε)) : L2 ε) = (x : L2 ε) := by sorry
