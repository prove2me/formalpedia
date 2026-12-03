-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBb.yLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:52:36.190041+00:00
-- url     : https://prove2.me/submissions/125d4128-5ead-4490-9996-2fa4d863724b

import Definitions.hex_80.hex_88.Def_Formalism_AdmissibleDesigns_KoEquivSmul
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_3e.hex_1d.Def_Formalism_AdmissibleDesigns_DisplayForms
import Definitions.hex_62.hex_d7.Def_Formalism_AdmissibleDesigns_URecApply
import Theorems.hex_5f.hex_58.Thm_Formalism_MainNotions_N_K_Topo_fgTop_RD
import Theorems.hex_e9.hex_25.Thm_Formalism_MainNotions_N_K_Topo_fracTop_addGroup_O
import Theorems.hex_e4.hex_17.Thm_Formalism_MainNotions_N_K_Topo_fracTop_smul_O
import Theorems.hex_56.hex_a9.Thm_Formalism_MainNotions_N_K_Topo_padicCoeff_O
import Theorems.hex_a7.hex_a1.Thm_Formalism_MainNotions_N_K_Topo_rTop_addGroup_RD
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_N_K_Topo_rTop_constSMul_RD
import Theorems.hex_e4.hex_90.Thm_Formalism_MainNotions_N_K_Topo_rTop_mul_RD
import Theorems.hex_fc.hex_17.Thm_Formalism_MainNotions_N_K_Topo_uElt_cont
import Theorems.hex_ac.hex_51.Thm_Formalism_RepresentationBoundsCohomology_FIN_lc_of_torsion
import Theorems.hex_9d.hex_5c.Thm_Formalism_RepresentationBoundsCohomology_FIN_pi_ko_torsion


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBb
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.MainNotions.N.K.TB
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.ShaT
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (g0 : GE D.nd)
  (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
namespace Formalism.MainNotions.N.K.TBb
theorem _root_.solution
    (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
    (hc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r) (c : Fin (D.R.t + 1)) (n : ℕ) :
    YLoc (O := D.nd.O i) (Mc i Dd c) Dd.r Dd.χ Dd.E (Dw i dc n) := by
  intro ψ _
  let _ := Formalism.MainNotions.N.K.Topo.fracTopology (D.nd.O i)
  let _ := Formalism.MainNotions.N.K.Topo.rTopology (D.nd.O i) Dd.R'
  have := Formalism.MainNotions.N.K.Topo.fracTop_addGroup_O i
  have := Formalism.MainNotions.N.K.Topo.fracTop_smul_O i
  have := Formalism.MainNotions.N.K.Topo.rTop_addGroup_RD i r π g0 eB e₁ s Dd hD
  have := Formalism.MainNotions.N.K.Topo.rTop_constSMul_RD i Dd
  have := Formalism.MainNotions.N.K.Topo.rTop_mul_RD i r π g0 eB e₁ s Dd hD
  have h := Formalism.RepresentationBoundsCohomology.FIN.lc_of_torsion (D.nd.l i) Dd.r Dd.χ Dd.E (Formalism.MainNotions.N.K.Topo.padicCoeff_O i)
    (Formalism.MainNotions.N.K.Topo.fgTop_RD i r π g0 eB e₁ s Dd hD) (Formalism.MainNotions.N.K.Topo.uElt_cont i r π g0 eB e₁ s Dd hD hc)
    (fun m => Formalism.RepresentationBoundsCohomology.FIN.pi_ko_torsion (D.nd.O i) _ m) ψ
  exact h.comp_continuous continuous_subtype_val
end Formalism.MainNotions.N.K.TBb
