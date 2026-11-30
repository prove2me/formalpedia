-- Prove2me | Theorems.hex_3c.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_kmap_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.ffa_kmap_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:58:53.497141+00:00
-- url     : https://prove2.me/theorems/3cf950e3-c22d-5fdd-826a-45ccc85dad21
-- title:
--   DS: ffa kmap zero
-- statement:
--   The DS construction uses the ffa kmap zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FormulaFA.lean#L370-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FormulaFA.lean#L370-L478

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}

theorem ReciprocityTheory.ChartRestriction.DS.ffa_kmap_zero (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (B : T.V →ₗ[ℂ] L2 ε) (hB : ∀ (k : S7.KG ε) (v : T.V), B (T.op k v) = rreg ε (S7.toMK k) (B v))
    (hrange : ∀ v, B v ∈ Hlam ε Ψ v₀)
    (horth : ∀ v v' : T.V, inner ℂ (B v') (uniformisationL2 ε Ψ v₀ v) = 0) : B = 0 := by sorry
