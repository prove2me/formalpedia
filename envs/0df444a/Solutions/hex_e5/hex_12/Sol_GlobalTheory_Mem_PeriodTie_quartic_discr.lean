-- Prove2me | solution 1 for GlobalTheory.Mem.PeriodTie.quartic_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:39:07.511981+00:00
-- url     : https://prove2.me/submissions/5768a3c5-786d-4795-b3a5-240fffcb59ee

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution {G T x y : ℂ} (hx : 3 * x ^ 4 - 3 / 2 * G * x ^ 2 - 3 * T * x - G ^ 2 / 16 = 0)
    (hy : 3 * y ^ 4 - 3 / 2 * G * y ^ 2 - 3 * T * y - G ^ 2 / 16 = 0) (hxy : x ≠ y) :
    (G - 3 * (x + y) ^ 2) ^ 3 = G ^ 3 - 27 * T ^ 2 := by
  have h1 : T = (x + y) * (x ^ 2 + y ^ 2) - G * (x + y) / 2 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination (hy - hx) / 3)
  have h2 : -3 * (x * y) * ((x + y) ^ 2 - x * y) + 3 / 2 * G * (x * y) - G ^ 2 / 16 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination x * hy - y * hx)
  rw [h1]
  linear_combination 36 * (x + y) ^ 2 * h2
end GlobalTheory.Mem.PeriodTie
