-- Prove2me | Theorems.hex_40.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_conj_of_decomp
-- name    : Formalism.MainNotions.N.K.Norm.conj_of_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:01.095137+00:00
-- url     : https://prove2.me/theorems/40f506b5-4702-5827-a536-10d78d30b6dd
-- title:
--   Norm: conj of decomp
-- statement:
--   The Norm construction uses the conj of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L148-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L148-L173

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
variable {Γ : Type} {K : Type} [CommRing K] {r t : ℕ}

theorem Formalism.MainNotions.N.K.Norm.conj_of_decomp (M : Γ → Matrix (Fin (r + t)) (Fin (r + t)) K) (A : Γ → Matrix (Fin r) (Fin r) K)
    (d : Γ → Fin t → K) (e : (Fin (r + t) → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K)))
    (he : ∀ g u, e ((M g).mulVec u) = ((A g).mulVec (e u).1, fun c => d g c * (e u).2 c)) :
    IsConjM M (fun g => splitMat (A g) (d g)) := by sorry
