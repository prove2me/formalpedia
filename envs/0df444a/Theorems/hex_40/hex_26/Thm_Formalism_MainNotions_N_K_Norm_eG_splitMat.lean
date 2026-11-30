-- Prove2me | Theorems.hex_40.hex_26.Thm_Formalism_MainNotions_N_K_Norm_eG_splitMat
-- name    : Formalism.MainNotions.N.K.Norm.eG_splitMat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:28:51.970507+00:00
-- url     : https://prove2.me/theorems/4026b0d1-2df9-519e-a6d6-8ccb9272b705
-- title:
--   Norm: e G split Mat
-- statement:
--   The Norm construction uses the e G split Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L339-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L339-L347

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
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

theorem Formalism.MainNotions.N.K.Norm.eG_splitMat {K : Type} [CommRing K] {r t : ℕ} (A : Matrix (Fin r) (Fin r) K) (d : Fin t → K)
    (u : Fin (r + t) → K) :
    RepresentationBoundsCohomology.eG r t K ((splitMat A d).mulVec u) = (A.mulVec (RepresentationBoundsCohomology.eG r t K u).1, fun c => d c * (RepresentationBoundsCohomology.eG r t K u).2 c) := by sorry
