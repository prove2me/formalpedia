-- Prove2me | Theorems.hex_3e.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stRepro_integrable
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stRepro_integrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:20.815135+00:00
-- url     : https://prove2.me/theorems/3e5e8687-bcbe-51b3-a963-e0907e2fa268
-- title:
--   Mult1: st Repro integrable
-- statement:
--   The Mult1 construction uses the st Repro integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepro.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepro.lean#L146-L156

import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReproducingFormula
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stRepro_integrable (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D)
    (haM : aM k r ≤ X.a) {u v : X.Hs} (hu : u ∈ Vfl X) (hv : v ∈ Vfl X) :
    Integrable (fun y : Mt k r => ⟪X.σ (Matrix.of y) X.w, u⟫_ℂ • beOp D X (X.σ (Matrix.of y) X.w) v) D.μG := by sorry
