-- Prove2me | Theorems.hex_14.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_actDiag_mem_of_wK
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.actDiag_mem_of_wK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:09:19.639157+00:00
-- url     : https://prove2.me/theorems/14c12a0d-e211-54cf-b495-78ade5ad22d7
-- title:
--   TRGap: act Diag mem of w K
-- statement:
--   The TRGap construction uses the act Diag mem of w K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ActDiagMemOfWK.lean#L112-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ActDiagMemOfWK.lean#L112-L129

import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_e0.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ActDiagMemOfWK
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.actDiag_mem_of_wK (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (S' : Submodule ℂ (TensorProduct ℂ D (Fock n))) (hS : FiniteDimensional ℂ S')
    (hK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ S', wK hD hk y ∈ S')
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) {y : TensorProduct ℂ D (Fock n)} (hy : y ∈ S') :
    actM (diagE ε (eT E) cpT cmT) X y ∈ S' := by sorry
