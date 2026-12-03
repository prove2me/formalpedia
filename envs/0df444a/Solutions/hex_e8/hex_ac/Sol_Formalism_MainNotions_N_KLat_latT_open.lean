-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.latT_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:54.920894+00:00
-- url     : https://prove2.me/submissions/90b9aae9-803c-4e1e-9186-b638f7c13d19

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
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (hF : FracTop O) :
    IsOpen ((latT : Submodule O (n → FractionRing O)) : Set (n → FractionRing O)) := by
  have h : ((latT : Submodule O (n → FractionRing O)) : Set (n → FractionRing O)) =
      Set.univ.pi fun _ => Set.range (algebraMap O (FractionRing O)) := by
    ext x
    simp only [SetLike.mem_coe, mem_latT, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range]
    constructor
    · rintro ⟨y, rfl⟩ a
      exact ⟨y a, rfl⟩
    · intro h
      choose y hy using h
      exact ⟨y, funext fun a => (hy a).symm⟩
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun a _ => hF.emb.isOpen_range
end Formalism.MainNotions.N.KLat
