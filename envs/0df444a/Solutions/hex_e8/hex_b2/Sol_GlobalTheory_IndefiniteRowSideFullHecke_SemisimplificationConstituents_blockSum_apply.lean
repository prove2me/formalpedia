-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:43:23.149268+00:00
-- url     : https://prove2.me/submissions/a82f30c7-8c0f-412f-b06c-5aef245db30d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {k : Type} [Field k] {Γ : Type} [Group Γ]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
theorem _root_.solution {r t : ℕ} (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ)) (g : Γ)
    (u : (Fin r → k) × (Fin t → k)) :
    blockSum ρ χ g u = ((ρ g).mulVec u.1, fun c => ((χ c g : kˣ) : k) * u.2 c) := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · rfl
  · rfl
end GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
