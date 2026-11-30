-- Prove2me | Theorems.hex_2f.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_trOp_kSpan
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_kSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T14:31:38.280167+00:00
-- url     : https://prove2.me/theorems/2fb4ea6b-ed08-5271-a4aa-d3050796a3c3
-- title:
--   KType Isomorphism: tr Op k Span
-- statement:
--   The KType Isomorphism construction uses the tr Op k Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L53-L67

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_kSpan (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ V) {w : V}
    (hT : kSpan ε F w = ⊤) : kSpan ε (trOp F) (eV V w) = ⊤ := by sorry
