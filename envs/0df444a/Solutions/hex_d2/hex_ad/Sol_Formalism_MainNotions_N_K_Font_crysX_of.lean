-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.crysX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:51:43.693159+00:00
-- url     : https://prove2.me/submissions/7c4e6325-e22b-49fd-83cc-a2d5455e16d2

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
import Theorems.hex_a9.hex_4e.Thm_Formalism_MainNotions_N_K_Font_phiX_equiv
import Theorems.hex_c6.hex_26.Thm_Formalism_MainNotions_N_K_Font_crys_of_mat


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
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (g0 : GE D.nd)
  (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π)
    (hD : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0
      eB e₁ s Dd) (x' : Dd.X') (l : K.Col i dc) :
    KDim.CrysX i dc Dd.r Dd.χ x' l := by
  have hn := col_over i dc l
  have hc := (hG2 _ hn (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn)).2 (Dd.p x')
  unfold KDim.CrysX
  exact crys_of_mat _ _ _ (phiL i Dd x' hn) (phiX_equiv i dc r π g0 eB e₁ s Dd hD x' _ hn) hc
end Formalism.MainNotions.N.K.Font
