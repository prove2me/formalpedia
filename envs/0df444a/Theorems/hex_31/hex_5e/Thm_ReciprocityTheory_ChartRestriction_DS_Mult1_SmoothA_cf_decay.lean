-- Prove2me | Theorems.hex_31.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_cf_decay
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.cf_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:50:37.153751+00:00
-- url     : https://prove2.me/theorems/315e6dfa-5ad6-54b6-8af5-82541fb3f9e9
-- title:
--   Smooth A: cf decay
-- statement:
--   The Smooth A construction uses the cf decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmooth.lean#L262-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmooth.lean#L262-L359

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.cf_decay (hGL : GNLower) (ha : 0 ≤ X.a) {T T' : Set (Mt k r)} (hT : IsCompact T)
    (hT' : IsCompact T') :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ Ψ Ψ' : Mat k r → ℂ, Continuous Ψ → Continuous Ψ' →
      tsupport Ψ ⊆ T → tsupport Ψ' ⊆ T' → ∀ M M' : ℝ, (∀ x, ‖Ψ x‖ ≤ M) → (∀ x, ‖Ψ' x‖ ≤ M') →
      ∀ g ∈ GV k r, ‖cf D X Ψ Ψ' g‖ ≤ κ * M * M' * gN g ^ (-X.a) := by sorry
