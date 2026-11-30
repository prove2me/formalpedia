-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.shaBound_of_globalIndex_of_colength_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:14:26.757374+00:00
-- url     : https://prove2.me/submissions/e6426912-5208-46d9-b352-a0b0bf072604

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_4d.hex_ed.Thm_Formalism_MainNotions_EmbeddingTypes_length_bound_of_norm_bound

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
variable {ep : Bool}
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ) (hL : hypL i)
    (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i)
    (hN5 : LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') cB)
    (hTB : TruncatedSeriesCountingIdentities.admTB i r π cB) (hJ : JumpConditions i ρ π dc) (hRow : ColengthRowPlaceBound i r ρ π dc e' c0)
    (hLift : LiftExponentColumn i r dc e') : ShaBoundTheoremB i ρ π dc e' c0 cB := by
  intro hs hsha _
  obtain ⟨-, -, -, hg0, hg1⟩ := hL
  obtain ⟨-, hdecl⟩ := hD
  exact length_bound_of_norm_bound i r ρ π dc hdecl e' c0 cB hN5 hJ hRow hLift hTB hg0 hg1 hπ hs hsha
end Formalism.MainNotions.EmbeddingTypes
