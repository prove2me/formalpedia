-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Dat.hs_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:11:51.472963+00:00
-- url     : https://prove2.me/submissions/2a3b46f9-16bb-4aa6-8a1c-fd84800d4dbe

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_hst2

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
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)
namespace Formalism.MainNotions.LemmaBAlt.B2.Dat
theorem _root_.solution (h0 : d.hs 0 = r + K) : ∀ j, r + K ≤ d.hs j + j
  | 0 => by omega
  | j + 1 => by have := solution h0 j; have := d.hst2 j; omega
end Formalism.MainNotions.LemmaBAlt.B2.Dat
