-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.ZZ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:17.358331+00:00
-- url     : https://prove2.me/submissions/5aa9c267-1f1d-4837-aa6a-9653ac1730ad

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Theorems.hex_c5.hex_98.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_zero
import Theorems.hex_37.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_unused
import Theorems.hex_2d.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_used
import Theorems.hex_21.hex_17.Thm_Formalism_MainNotions_LemmaBAlt_colStep_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (Sg : Subalgebra A R) (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hx : ∀ i b, x i b ∈ Sg) (j : ℕ) (hj : j ≤ N) :
    ∀ (s : ℤ) (J : Finset (Fin k)), ZZ p x pos mu c j s J ∈ Sg := by
  induction j with
  | zero =>
    intro s J; rw [ZZ_zero]; unfold extOne; split_ifs
    · exact Sg.one_mem
    · exact Sg.zero_mem
  | succ j ih =>
    intro s J
    have h : j < N := hj
    by_cases hu : colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c
    · rw [ZZ_unused p x pos mu c s j h hu]; exact ih (by omega) s J
    · rw [ZZ_used p x pos mu c s j h hu]
      exact Sg.pow_mem (colStep_mem Sg _ _ _ _ _ (hx _) (ih (by omega) _) J) _
end Formalism.MainNotions.LemmaBAlt
