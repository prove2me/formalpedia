-- Prove2me | solution 1 for UpperTheory.V.B5.coeff_coefMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:24.989122+00:00
-- url     : https://prove2.me/submissions/d43a6ae3-18af-47eb-bbd9-ecb3ba843fad

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_af.hex_5f.Thm_UpperTheory_V_B5_coefMap_eq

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
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution (B : Type) [CommRing B] (z : MonoidAlgebra ℤ Γ) (g : Γ) :
    (coefMap B Γ z).coeff g = ((z.coeff g : ℤ) : B) := by
  simp [coefMap_eq]
end UpperTheory.V.B5
