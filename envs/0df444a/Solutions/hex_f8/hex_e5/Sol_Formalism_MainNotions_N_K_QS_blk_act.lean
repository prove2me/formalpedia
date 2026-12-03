-- Prove2me | solution 1 for Formalism.MainNotions.N.K.QS.blk_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:44:54.708158+00:00
-- url     : https://prove2.me/submissions/d1fed64d-9694-40a1-8ccd-08a33ad6352f

import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_cc.hex_01.Def_Formalism_AdmissibleDesigns_CharacterTrivialWhereLattice
import Theorems.hex_c3.hex_bf.Thm_Formalism_MainNotions_N_K_QS_blk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.QS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))} {π : D.nd.X i}
  {Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R)}
namespace Formalism.MainNotions.N.K.QS
theorem _root_.solution (c' : Fin D.R.t) (a : Dd.R') (m : blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk c'.succ) (hE : Ev r π Dd) :
    a • m = (Dd.ρπ a (Fin.natAdd D.R.r c') (Fin.natAdd D.R.r c')) • m := by
  funext k
  have hk : ∀ j : {a // RepresentationBoundsCohomology.blk D.R a = c'.succ}, j = k := by
    intro j
    apply Subtype.ext
    rw [blk_eq j.1 j.2, blk_eq k.1 k.2]
  show ∑ j, (Dd.ρk c'.succ a) k j • m j = _
  rw [Finset.sum_eq_single k (fun j _ hj => absurd (hk j) hj) (fun h => absurd (Finset.mem_univ k) h)]
  rw [← hE.ρk_eval]
  show Dd.ρπ a k.1 k.1 • m k = Dd.ρπ a (Fin.natAdd D.R.r c') (Fin.natAdd D.R.r c') • m k
  rw [blk_eq k.1 k.2]
end Formalism.MainNotions.N.K.QS
