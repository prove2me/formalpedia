-- Prove2me | solution 1 for Formalism.MainNotions.inNonzeroPlaces_recursive_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:56.949797+00:00
-- url     : https://prove2.me/submissions/561058d1-a76b-4acd-8a07-d5e1a92bb90c

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
import Theorems.hex_8e.hex_87.Thm_Formalism_MainNotions_nonzeroIndexPlace_iff_exists_setAt
import Theorems.hex_c6.hex_de.Thm_Formalism_MainNotions_exists_placeOver_of_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (W : Set (HeightOneSpectrum (𝓞 D.LL0)))
    (hW : ∀ w', D.what₂.muAt w' ≠ D.what₂.mu0 ↔ ∃ v ∈ W, PlaceLiesOver D w' v) (i : D.ntw.Tw) :
    D.ntw.NonzeroIndexPlace i ↔ ∃ v ∈ W, SetAt D i v :=
  nonzeroIndexPlace_iff_exists_setAt D W hW (fun v _ => exists_placeOver_of_place D v) i
end Formalism.MainNotions
