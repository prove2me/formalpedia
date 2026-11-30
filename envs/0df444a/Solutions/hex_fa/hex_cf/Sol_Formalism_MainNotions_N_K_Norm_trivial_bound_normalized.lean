-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.trivial_bound_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:16.311411+00:00
-- url     : https://prove2.me/submissions/c4d7478b-21ca-415c-95de-b9251d10b272

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_1f.hex_4d.Thm_Formalism_MainNotions_N_K_Norm_conj_twistM
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
import Theorems.hex_8c.hex_7c.Thm_Formalism_MainNotions_N_K_Norm_conj_locC
import Theorems.hex_0a.hex_06.Thm_Formalism_MainNotions_N_K_Norm_jd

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
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (cB : ℕ) (h : TruncatedSeriesCountingIdentities.admTB i r π cB) :
    TruncatedSeriesCountingIdentities.admTB i (rN i r ρ π) π cB := by
  intro w hw C hC
  have ht : IsConjM ⇑(TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r π)) ⇑(TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i (rN i r ρ π) π)) :=
    conj_locC i C (conj_twistM _ (conjK i r ρ π hd π) _)
  have hset : (fun τ => {a | IsJumpV (Br.PD D.loc D.nbr i w hw)
      (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i (rN i r ρ π) π))) τ a}) =
      (fun τ => {a | IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r π))) τ a}) :=
    funext fun τ => Set.ext fun a => ((jd _ ht).2.2 τ a).symm
  have := h w hw C hC
  rw [← hset] at this
  exact this
end Formalism.MainNotions.N.K.Norm
