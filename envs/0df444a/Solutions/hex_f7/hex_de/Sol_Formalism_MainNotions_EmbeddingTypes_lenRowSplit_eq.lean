-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.lenRowSplit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:58:04.026544+00:00
-- url     : https://prove2.me/submissions/cd182e71-4599-4bfa-baa5-31b6527ef9d7

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_17.hex_6f.Thm_Formalism_MainNotions_EmbeddingTypes_backPl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    {u v : HeightOneSpectrum (𝓞 D.host.E)} (hu : u ∈ dc.col) (huv : IsConjPl D.host u v) :
    lenRowSplit i dc e' c0 v = rowNum e' c0 u := by
  unfold lenRowSplit
  rw [backPl_eq i dc hu huv]
end Formalism.MainNotions.EmbeddingTypes
