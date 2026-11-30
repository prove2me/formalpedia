-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.cm_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:00.526886+00:00
-- url     : https://prove2.me/submissions/c49e061b-64ae-430f-88f0-d083b3d2eabd

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CyclotomicQExpansion
theorem _root_.solution (c : ℚ → R) (φ : HahnSeries ℚ R) (r : ℚ) : (cm c φ).coeff r = c r * φ.coeff r := rfl
end GlobalTheory.CyclotomicQExpansion
