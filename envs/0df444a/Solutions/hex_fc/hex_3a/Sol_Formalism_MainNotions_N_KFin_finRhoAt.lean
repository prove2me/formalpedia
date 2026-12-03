-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.finRhoAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:49:19.437692+00:00
-- url     : https://prove2.me/submissions/24d3dbce-a63f-4999-b1b2-60988ed4badf

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_9f.hex_0c.Thm_Formalism_MainNotions_N_KFin_FfG_sat
import Theorems.hex_4b.hex_24.Thm_Formalism_MainNotions_N_KFin_kapG_basis
import Theorems.hex_bc.hex_93.Thm_Formalism_MainNotions_N_KFin_kapG_mem
import Theorems.hex_bc.hex_bd.Thm_P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2
import Theorems.hex_1e.hex_4f.Thm_Formalism_MainNotions_N_KFin_iL_equiv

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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (l : K.Col i dc) (hB : CobFin i dc Dd l) (hL : LatBasis i dc Dd ρ π l) :
    KHf.FinRhoAt i dc Dd.r Dd.χ (Ffr i dc Dd) (jr i dc ρ π) (κ i dc Dd ρ π) (κz i dc Dd ρ π) l := by
  unfold KHf.FinRhoAt
  refine ⟨fun a g => (κ_mem i dc Dd ρ π l a g).symm, ?_, fun a => ?_, ?_, ?_⟩
  · intro c z hc hz
    exact FfG_sat _ _ _ _ hB (iL_equiv i dc Dd l) c z hc hz
  · exact kapG_mem _ _ _ _ a
  · exact (kapG_basis (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l) hL).1
  · exact (kapG_basis (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l) hL).2
end Formalism.MainNotions.N.KFin
