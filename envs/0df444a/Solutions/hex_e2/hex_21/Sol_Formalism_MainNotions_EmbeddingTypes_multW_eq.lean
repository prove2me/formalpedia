-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.multW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:29:14.256327+00:00
-- url     : https://prove2.me/submissions/6ae36a0c-f41c-4c2e-843d-a457a4d228f0

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_72.hex_6b.Thm_Formalism_MainNotions_EmbeddingTypes_multW_of_shape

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
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (hπ : π ∈ D.nd.Z i) (hg0 : D.nd.l i ≠ D.host.g 0) (hg1 : D.nd.l i ≠ D.host.g 1)
    (hBl : ambBlock i r ρ π) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : CoefExt D i w hw)
    (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) (sgn : ℤ) (Cl Lo : Finset ℤ)
    (hs : ShapeJumps D.R.k D.R.m D.R.t sgn Cl Lo
      (multV (Br.PD D.loc D.nbr i w hw) (matRep (locC C (rTwO D.nd i r π))) τ)) (a : ℤ) :
    multV (Br.PD D.loc D.nbr i w hw) (matRep (locC C (WpO D.nd i ρ π))) τ a =
      if a ∈ Cl ∪ Lo then 1 else 0 := by
  obtain ⟨hadd, hc⟩ := hBl hπ hg0 hg1 w hw C τ
  exact multW_of_shape D.R.k D.R.m D.R.t sgn Cl Lo _ _ _ hs hadd hc a
end Formalism.MainNotions.EmbeddingTypes
