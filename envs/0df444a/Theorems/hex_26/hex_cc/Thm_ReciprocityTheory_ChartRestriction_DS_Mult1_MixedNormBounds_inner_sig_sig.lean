-- Prove2me | Theorems.hex_26.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MixedNormBounds_inner_sig_sig
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.inner_sig_sig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:45:56.03352+00:00
-- url     : https://prove2.me/theorems/26cc6676-2d88-5954-b5c2-69c3d39fa3df
-- title:
--   Mixed Norm Bounds: inner sig sig
-- statement:
--   The Mixed Norm Bounds construction uses the inner sig sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L46-L47

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_b6.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ConjugateNormInequalities
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.inner_sig_sig (X : SigData k r) {h : Mat k r} (hh : h ∈ GV k r) (a b : X.Hs) :
    ⟪X.σ h a, X.σ h b⟫_ℂ = ⟪a, b⟫_ℂ := by sorry
