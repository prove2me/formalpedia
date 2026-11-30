-- Prove2me | Theorems.hex_02.hex_19.Thm_Formalism_MainNotions_EmbeddingTypes_exists_std
-- name    : Formalism.MainNotions.EmbeddingTypes.exists_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:49:49.059672+00:00
-- url     : https://prove2.me/theorems/02191160-9391-407f-ae45-860b4d36df63
-- title:
--   Embedding Types: exists std
-- statement:
--   The Embedding Types construction uses the exists std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L901-L908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L901-L908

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
variable {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : w ∈ placesOver D.host.E (D.nd.l i)}
variable (C : CoefExt D i w hw)

theorem Formalism.MainNotions.EmbeddingTypes.exists_std {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    ∃ L2 : Lattice (O := ↥(OL C.LL)) (matRep (locC C M)), IsStd C L2 := by sorry
