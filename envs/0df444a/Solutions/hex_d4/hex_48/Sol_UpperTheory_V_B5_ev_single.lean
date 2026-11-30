-- Prove2me | solution 1 for UpperTheory.V.B5.ev_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:02:57.22969+00:00
-- url     : https://prove2.me/submissions/035640b1-a42b-4353-862b-b1f4f37bcf4a

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable {Γ : Type} [CommGroup Γ]
namespace UpperTheory.V.B5
theorem _root_.solution (A : Type) [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] (χ : Γ →* Ωˣ) (g : Γ) (s : A) :
    ev A χ (MonoidAlgebra.single g s) = algebraMap A Ω s * ((χ g : Ωˣ) : Ω) := by
  simp [ev, Algebra.smul_def]
end UpperTheory.V.B5
