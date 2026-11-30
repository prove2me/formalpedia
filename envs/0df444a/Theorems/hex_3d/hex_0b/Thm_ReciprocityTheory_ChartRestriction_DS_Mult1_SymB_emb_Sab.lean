-- Prove2me | Theorems.hex_3d.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_emb_Sab
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.emb_Sab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:40:08.391181+00:00
-- url     : https://prove2.me/theorems/3d0b54a4-bdbb-53b7-aeab-a4c5473e41d4
-- title:
--   Sym B: emb Sab
-- statement:
--   The Sym B construction uses the emb Sab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L67-L73

import Definitions.hex_de.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BigCellCommuteFrameElement
import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.emb_Sab {a b : Mat k r} (ha : IsUnit a.det) (hb : IsUnit b.det) : MeasurableEmbedding (Sab a b) := by sorry
