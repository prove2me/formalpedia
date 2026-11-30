-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.abs_irreducible_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:21.225238+00:00
-- url     : https://prove2.me/submissions/0170b99b-6ac4-468f-907e-d23ea5e7c316

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
import Theorems.hex_ac.hex_6f.Thm_Formalism_MainNotions_N_K_Norm_absIrrDistinct_congr
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_N_K_Norm_exists_equiv_of_conj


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
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : ∀ x, AbsIrrDistinct (repK D.nd i r x)) (x : D.nd.X i) :
    AbsIrrDistinct (repK D.nd i (rN i r ρ π) x) := by
  obtain ⟨e, he⟩ := exists_equiv_of_conj (M := mapM (toK D.nd i) (rO D.nd i r x))
    (M' := mapM (toK D.nd i) (rO D.nd i (rN i r ρ π) x)) (conjK i r ρ π hd x)
  exact absIrrDistinct_congr e he (h x)
end Formalism.MainNotions.N.K.Norm
