-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.det_cti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:49.076401+00:00
-- url     : https://prove2.me/submissions/7de2775f-0cd0-4ced-8809-39e15fe5520e

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution (σ : A →+* A) (g : GL n A) :
    GeneralLinearGroup.det (cti σ g) = Units.map σ.toMonoidHom (GeneralLinearGroup.det g⁻¹) :=
  Units.ext ((det_transpose _).trans (σ.map_det _).symm)
end GlobalTheory.Eis.Conv
