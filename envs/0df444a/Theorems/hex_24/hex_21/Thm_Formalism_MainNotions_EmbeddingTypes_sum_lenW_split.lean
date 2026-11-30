-- Prove2me | Theorems.hex_24.hex_21.Thm_Formalism_MainNotions_EmbeddingTypes_sum_lenW_split
-- name    : Formalism.MainNotions.EmbeddingTypes.sum_lenW_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:15:03.628728+00:00
-- url     : https://prove2.me/theorems/2421f385-0fa1-5831-a543-5e5a163e8107
-- title:
--   Embedding Types: sum len W split
-- statement:
--   The Embedding Types construction uses the sum len W split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L688-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L688-L740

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
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.EmbeddingTypes.sum_lenW_split (hdecl : RowsAreConj i dc) (e' : ℕ)
    (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (hJ : ∀ u (hu : u ∈ dc.col), Br.jW D.loc D.nbr i u ((dc.cover u).1 (Or.inr hu)) ρ π ≤
      locDeg D.host.E u * D.R.m) :
    ∑ w ∈ dc.row ∪ dc.col,
        Formalism.MainNotions.TruncatedSeriesCountingIdentities.lenW i ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') w ≤
      ∑ u ∈ dc.col, ((e' : ℚ) + (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * ((e' : ℚ) + D.nd.vdel i) +
        2 * D.nd.vdel i + Br.h0W i u ρ π +
        (locDeg D.host.E u : ℚ) * (D.R.m : ℚ) * (e' : ℚ) + (D.R.r : ℚ) * (c0 u : ℚ)) := by sorry
