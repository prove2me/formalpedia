-- Prove2me | solution 1 for Formalism.MainNotions.N.KRowA.rowSub_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:01:05.409151+00:00
-- url     : https://prove2.me/submissions/b539aab5-e62e-4105-912c-6261cb5e57ef

import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Definitions.hex_74.hex_b5.Def_Formalism_AdmissibleDesigns_IdempotentPartFiniteAndFree
import Definitions.hex_76.hex_00.Def_Formalism_AdmissibleDesigns_PiEquiv2
import Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
import Theorems.hex_b9.hex_fe.Thm_Formalism_MainNotions_N_KLift_ringDef_lift
import Theorems.hex_e0.hex_bb.Thm_Formalism_MainNotions_N_KRowA_idempotent_part_finite_and_free
import Theorems.hex_61.hex_82.Thm_Formalism_MainNotions_N_KRowA_rowSub_at
import Theorems.hex_a7.hex_a1.Thm_Formalism_MainNotions_N_K_Topo_rTop_addGroup_RD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
attribute [local instance 2000] K.Topo.fracTopology K.Topo.rTopology
open Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
include hD
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.KRowA
theorem _root_.solution :
    haveI := Topo.rTop_addGroup_RD i r π g0 eB e₁ s Dd hD
    KRow.RowSub (ρ₁ := rho1 i Dd) i dc r := by
  haveI := Topo.rTop_addGroup_RD i r π g0 eB e₁ s Dd hD
  obtain ⟨hr', hsm, hχ⟩ := KLift.ringDef_lift i r Dd hD
  haveI := (idempotent_part_finite_and_free i r π g0 eB e₁ s Dd hD).1
  haveI := (idempotent_part_finite_and_free i r π g0 eB e₁ s Dd hD).2
  intro n _ hn
  exact rowSub_at i dc r Dd hr' hsm hχ hn
end Formalism.MainNotions.N.KRowA
