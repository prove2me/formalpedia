-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.plOf_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:10.930429+00:00
-- url     : https://prove2.me/submissions/ebadbcb2-e11c-490f-ac1f-899e302c610a

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_03.hex_d9.Thm_Formalism_MainNotions_BesselShellMomentBounds_plEmb_mem
import Theorems.hex_02.hex_4c.Thm_Formalism_MainNotions_BesselShellMomentBounds_cm_iff
import Theorems.hex_3d.hex_e6.Thm_Formalism_MainNotions_BesselShellMomentBounds_conj_eq
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution : Function.Bijective (plOf D) := by
  constructor
  · intro v v' h
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    · have := (factEmb D.R D.host).1.1 h
      exact D.eTau.injective (Subtype.ext this)
    · exfalso
      rw [conj_eq] at h
      have h1 := (cm_iff D (plEmb D v)).1 (plEmb_mem D v)
      rw [h] at h1
      exact h1 (plEmb_mem D v')
  · intro w
    obtain ⟨g, hg⟩ := (factEmb D.R D.host).1.2 w.embedding
    by_cases hP : g ∈ D.R.Psi
    · refine ⟨D.eTau.symm ⟨g, hP⟩, ?_⟩
      unfold plOf plEmb
      rw [Equiv.apply_symm_apply]
      show InfinitePlace.mk (D.host.emb g) = w
      rw [hg, InfinitePlace.mk_embedding]
    · have h1 : w.embedding ∉ D.host.cmType := by
        rw [← hg]; exact fun h => hP (((factEmb D.R D.host).2 g).1 h)
      have h2 : (starRingEnd ℂ).comp w.embedding ∈ D.host.cmType := by
        by_contra h3
        exact h1 ((cm_iff D _).2 h3)
      obtain ⟨g', hg'⟩ := (factEmb D.R D.host).1.2 ((starRingEnd ℂ).comp w.embedding)
      have hP' : g' ∈ D.R.Psi := ((factEmb D.R D.host).2 g').1 (by rw [hg']; exact h2)
      refine ⟨D.eTau.symm ⟨g', hP'⟩, ?_⟩
      unfold plOf plEmb
      rw [Equiv.apply_symm_apply]
      show InfinitePlace.mk (D.host.emb g') = w
      rw [hg', ← conj_eq, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
end Formalism.MainNotions.BesselShellMomentBounds
