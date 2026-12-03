-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.contAction_repV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:41.589958+00:00
-- url     : https://prove2.me/submissions/f12e3f19-d427-480f-9650-22785e2a26a7

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
variable {Γ : Type} [Group Γ]
variable [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (M : Γ →* Matrix n n O) (hM : ∀ a b, Continuous fun g => M g a b) :
    ContAction (repV M) := by
  show Continuous fun p : Γ × (n → FractionRing O) => repV M p.1 p.2
  refine continuous_pi fun a => ?_
  simp only [repV_apply, matK_mulVec]
  exact continuous_finset_sum _ fun j _ =>
    ((hM a j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)
end Formalism.MainNotions.N.KLat
