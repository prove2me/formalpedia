-- Prove2me | Theorems.hex_01.hex_65.Thm_Formalism_MainNotions_EmbeddingTypes_length_bound_of_admitted
-- name    : Formalism.MainNotions.EmbeddingTypes.length_bound_of_admitted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:10:15.038563+00:00
-- url     : https://prove2.me/theorems/0165b413-ba52-4b4b-a146-8d15a902ad4a
-- title:
--   Embedding Types: length bound of admitted
-- statement:
--   The Embedding Types construction uses the length bound of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L961-L993
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L961-L993

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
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
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.EmbeddingTypes.length_bound_of_admitted (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hL : hypL i)
    (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i) (hG2 : admG2 i r ep) (hBl : ambBlock i r ρ π)
    (hBK : admBK i) (hTie : TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i) (hLift : LiftExponentDualPlaces i r dc e') (hH0 : H0ColumnLengthBound i ρ π dc c0)
    (hDual : ambDual i ρ π dc) (hT2 : ambT2 i ρ π dc) (hFil : ambFil i r ρ π dc)
    (hH1f : H1fFiniteRankTorsion i ρ π dc) (hCont : ambCont i r ρ π) (hTD : ambTypeD i ep) :
    ColengthRowPlaceBound i r ρ π dc e' c0 := by sorry
