-- Prove2me | Theorems.hex_10.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_dLR_cf
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.dLR_cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:32.37013+00:00
-- url     : https://prove2.me/theorems/109c95ad-d607-5c83-b5cf-e8e1ece55874
-- title:
--   Smooth A: d LR cf
-- statement:
--   The Smooth A construction uses the d LR cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmooth.lean#L244-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmooth.lean#L244-L254

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.dLR_cf {Φ Φ' : Mat k r → ℂ} (hΦ : TG Φ) (hΦ' : TG Φ') (v : List (Mat k r))
    (hv : ∀ Y ∈ v, inLie k r Y) :
    ∀ u : List (Mat k r), (∀ Y ∈ u, inLie k r Y) → ∀ g ∈ GV k r,
      dLR u v (cf D X Φ Φ') g = cf D X (Dw v Φ) (Dw u Φ') g
  := by sorry
