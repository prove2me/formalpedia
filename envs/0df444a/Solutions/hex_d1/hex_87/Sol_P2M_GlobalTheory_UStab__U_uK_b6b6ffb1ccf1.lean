-- Prove2me | solution 1 for P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:36.923493+00:00
-- url     : https://prove2.me/submissions/f19a1714-3b6f-4948-975e-a106439fddaa

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
include hm hi
namespace GlobalTheory.UStab
theorem _root_.solution (x : Cˣ) :
    σU (sK s K) (sK_mul s K hm) (sK_sK s K hi) (uK K x) = uK K (σU s hm hi x) := by
  ext; rfl
end GlobalTheory.UStab
