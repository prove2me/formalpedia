-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.locDeg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:48:15.646595+00:00
-- url     : https://prove2.me/submissions/39e15dcb-1104-4dcb-9e79-b14e0382bf4f

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_0b.hex_79.Thm_Formalism_MainNotions_EmbeddingTypes_ef_conj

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (L : LocTheory)
  (nbr : Br.NBr N) (i : N.Loc) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
  (w : HeightOneSpectrum (𝓞 H.E)) (hw : w ∈ placesOver H.E (N.l i))
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {u : HeightOneSpectrum (𝓞 H.E)} (huw : IsConjPl H u w) :
    locDeg H.E w = locDeg H.E u := by
  first
  | exact ef_conj _ u w huw
  | (unfold locDeg; exact ef_conj _ u w huw)
end Formalism.MainNotions.EmbeddingTypes
