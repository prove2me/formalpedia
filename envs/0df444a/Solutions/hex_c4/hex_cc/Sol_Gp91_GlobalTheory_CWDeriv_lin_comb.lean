-- Prove2me | solution 1 for Gp91.GlobalTheory.CWDeriv.lin_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T01:51:00.997698+00:00
-- url     : https://prove2.me/submissions/960863e8-c690-4a28-8e3c-223753712545

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_97.hex_f5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.CWDeriv
open Filter Topology PI.UpqRep
open scoped ContDiff
variable {k r : ℕ}
namespace Gp91.GlobalTheory.CWDeriv
theorem _root_.solution {R : Rep k r} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Bm : R.H → V}
    (ha : ∀ v ∈ R.sm, ∀ w ∈ R.sm, Bm (v + w) = Bm v + Bm w) (hs : ∀ (a : ℂ), ∀ v ∈ R.sm, Bm (a • v) = a • Bm v)
    (a : ℂ) {x y z : R.H} (hx : x ∈ R.sm) (hy : y ∈ R.sm) (hz : z ∈ R.sm) :
    Bm (a • (x - y) - z) = a • (Bm x - Bm y) - Bm z := by
  have hsub : ∀ v ∈ R.sm, ∀ w ∈ R.sm, Bm (v - w) = Bm v - Bm w := by
    intro v hv w hw
    have := ha _ (R.smSub.sub_mem hv hw) w hw
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  rw [hsub _ (R.smSub.smul_mem a (R.smSub.sub_mem hx hy)) _ hz, hs a _ (R.smSub.sub_mem hx hy), hsub _ hx _ hy]
end Gp91.GlobalTheory.CWDeriv
