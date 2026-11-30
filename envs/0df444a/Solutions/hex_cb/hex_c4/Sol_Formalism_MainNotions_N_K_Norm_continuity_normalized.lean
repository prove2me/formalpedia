-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.continuity_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:54:14.417296+00:00
-- url     : https://prove2.me/submissions/fb808af9-e3ee-4f32-99aa-90c52466c9ce

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_bb.hex_74.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_self
import Theorems.hex_f9.hex_65.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_ne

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
theorem _root_.solution (hc : RhoCont i ρ π) (h : TruncatedSeriesCountingIdentities.FamilyContinuous i r) : TruncatedSeriesCountingIdentities.FamilyContinuous i (rN i r ρ π) := by
  intro x
  by_cases hx : x = π
  · subst hx
    have hc2 : Continuous (fun g => splitMat (t := D.R.t) (rhoO D.nd i ρ x g) (chiVec D.R.t (D.nd.chi i) g)) := by
      unfold splitMat
      refine Continuous.matrix_reindex ?_ _ _
      refine Continuous.matrix_fromBlocks hc continuous_const continuous_const ?_
      refine Continuous.matrix_diagonal ?_
      exact continuous_pi fun c => D.nd.chi_cont i ((c : ℕ) + 1)
    exact hc2.congr (fun g => (rO_rN_self i r ρ x g).symm)
  · have e : (fun g => rO D.nd i (rN i r ρ π) x g) = fun g => rO D.nd i r x g := by
      rw [rO_rN_ne i r ρ π hx]
    rw [e]
    exact h x
end Formalism.MainNotions.N.K.Norm
