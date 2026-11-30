-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admG6_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:23.855769+00:00
-- url     : https://prove2.me/submissions/164b5b56-5310-4a80-bb27-d5f4a2320536

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_45.hex_71.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_eigen
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : TruncatedSeriesCountingIdentities.admG6 i r) : TruncatedSeriesCountingIdentities.admG6 i (rN i r ρ π) := by
  intro x hx
  exact h x ((conjK i r ρ π hd x).eigen (fun g => toK D.nd i ((chiU D.nd i 1 g : (D.nd.O i)ˣ) : D.nd.O i)) hx)
end Formalism.MainNotions.N.K.Norm
