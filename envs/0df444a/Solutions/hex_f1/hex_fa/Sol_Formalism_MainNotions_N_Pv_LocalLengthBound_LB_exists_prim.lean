-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.LB.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:18.709802+00:00
-- url     : https://prove2.me/submissions/e285c0a8-07d4-4e2b-b22a-7cdd24744d77

import Mathlib
import Definitions.hex_6b.hex_77.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasics
import Definitions.hex_e9.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
theorem _root_.solution {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (N : ℕ) (hN : 0 < N) :
    ∃ ζ : F, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : F) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N F) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hN).ne')
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
