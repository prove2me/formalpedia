-- Prove2me | Theorems.hex_05.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_l_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.l_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:28.882325+00:00
-- url     : https://prove2.me/theorems/05c8381c-c619-53c6-9647-5129ed48c6c5
-- title:
--   Square Integrability On Orbit: l eq
-- statement:
--   The Square Integrability On Orbit construction uses the l eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntegrable.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntegrable.lean#L15-L21

import Definitions.hex_3f.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TranslateIntegrable
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
import Definitions.hex_03.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.l_eq (D : RealPlaceData k r Wp Wp) (X : SigData k r) {l : X.Hs → Wp} (hl : IsMultOneMap D X l) {v₀ : X.Hs}
    (hv₀ : v₀ ∈ Vfl X) (hne : l v₀ ≠ 0) {u : X.Hs} (hu : u ∈ Vfl X) :
    l u = (⟪l v₀, l v₀⟫_ℂ)⁻¹ • beOp D X u v₀ (l v₀) := by sorry
