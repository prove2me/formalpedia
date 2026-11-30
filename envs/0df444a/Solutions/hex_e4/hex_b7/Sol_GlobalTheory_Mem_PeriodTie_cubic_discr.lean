-- Prove2me | solution 1 for GlobalTheory.Mem.PeriodTie.cubic_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:51.056824+00:00
-- url     : https://prove2.me/submissions/622d32c7-660c-47ec-8330-202fff9208f4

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
theorem _root_.solution {G T x y : ℂ} (hx : 4 * x ^ 3 - G * x - T = 0) (hy : 4 * y ^ 3 - G * y - T = 0) (hxy : x ≠ y) :
    (4 * ((x - y) * (2 * x + y) * (x + 2 * y))) ^ 2 = G ^ 3 - 27 * T ^ 2 := by
  have h1 : G = 4 * (x ^ 2 + x * y + y ^ 2) :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination hy - hx)
  have h2 : T = 4 * x ^ 3 - G * x := by linear_combination -hx
  rw [h2, h1]; ring
end GlobalTheory.Mem.PeriodTie
