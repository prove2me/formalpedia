-- Prove2me | Theorems.hex_32.hex_85.Thm_GlobalTheory_SphEis_SphericalEisensteinCover_skew_rest
-- name    : GlobalTheory.SphEis.SphericalEisensteinCover.skew_rest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:07:47.96967+00:00
-- url     : https://prove2.me/theorems/328559e8-92c0-50ff-9db2-4d710a7a3052
-- title:
--   Spherical Eisenstein Cover: skew rest
-- statement:
--   The Spherical Eisenstein Cover construction uses the skew rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicUnipotentRadicalCoveredByLeviConjugates.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicUnipotentRadicalCoveredByLeviConjugates.lean#L50-L62

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_a0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipotenStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoordsStatement
import Definitions.hex_53.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLawStatement
import Definitions.hex_0a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRationalStatement
import Definitions.hex_41.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompactStatement
import Definitions.hex_7e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverSkewHermitianAdelicMatricesShrunkCompactStatement
import Definitions.hex_a4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicUnipotentRadicalCoveredByLeviConjugates
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.SphericalEisensteinCover
variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] (s : A →+* A)
variable {j m : ℕ} (K : Matrix (Fin m) (Fin m) A)

theorem GlobalTheory.SphEis.SphericalEisensteinCover.skew_rest (hs : ∀ x, s (s x) = x) (hk : ∀ (c : k) x, s (c • x) = c • s x) (hK : cT s K = K)
    (X y p : Matrix (Fin j) (Fin m) A) (c : Matrix (Fin j) (Fin j) A)
    (hc : c + cT s c + (X + (y + p)) * (K * cT s (X + (y + p))) = 0) :
    cT s (c + X * (K * cT s (X + (y + p))) - (2⁻¹ : k) • (X * (K * cT s X)) + (2⁻¹ : k) • (y * (K * cT s y)) +
      (2⁻¹ : k) • (p * (K * cT s p)) + y * (K * cT s p)) =
    -(c + X * (K * cT s (X + (y + p))) - (2⁻¹ : k) • (X * (K * cT s X)) + (2⁻¹ : k) • (y * (K * cT s y)) +
      (2⁻¹ : k) • (p * (K * cT s p)) + y * (K * cT s p)) := by sorry
