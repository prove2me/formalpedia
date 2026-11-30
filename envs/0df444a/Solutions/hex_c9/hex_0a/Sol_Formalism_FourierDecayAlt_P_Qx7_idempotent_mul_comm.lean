-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.idempotent_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:32:51.399927+00:00
-- url     : https://prove2.me/submissions/ebdb1aa7-aabb-431b-b813-bb933ddf752e

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (r s t : Matrix (Fin 2) (Fin 2) A) (D : ℂ)
    (hst : ∀ a b c d, (1 : ℂ) • (s a b * t c d - t c d * s a b) = s c b * t a d - t c b * s a d)
    (hts : ∀ a b c d, (-1 : ℂ) • (t a b * s c d - s c d * t a b) = t c b * s a d - s c b * t a d)
    (hsr : ∀ a b c d, (1 - D) • (s a b * r c d - r c d * s a b) = s c b * r a d - r c b * s a d)
    (hrt : ∀ a b c d, D • (r a b * t c d - t c d * r a b) = r c b * t a d - t c b * r a d)
    (a b : Fin 2) :
    (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r a b = r a b * (s 0 0 * t 1 1 - s 1 0 * t 0 1) := by
  fin_cases a <;> fin_cases b
  · show (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r 0 0 = r 0 0 * (s 0 0 * t 1 1 - s 1 0 * t 0 1)
    linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) (1 : ℂ) • (r 0 1 * hst 0 0 1 0) +
      (1 : ℂ) • (r 0 0 * hst 1 0 0 1) +
      (1 : ℂ) • (r 0 0 * hst 1 1 0 0) +
      (1 : ℂ) • (hsr 0 0 0 1 * t 1 0) +
      (-1 : ℂ) • (hsr 1 0 0 1 * t 0 0) +
      (D/2 : ℂ) • (r 0 1 * hts 0 0 1 0) +
      (-D/2 : ℂ) • (hts 0 0 1 0 * r 0 1) +
      (-D/2 : ℂ) • (r 0 1 * hts 1 0 0 0) +
      (D/2 : ℂ) • (hts 1 0 0 0 * r 0 1) +
      (-1 : ℂ) • (s 1 0 * hrt 0 1 0 0) +
      (1 : ℂ) • (s 0 0 * hrt 0 1 1 0)
  · show (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r 0 1 = r 0 1 * (s 0 0 * t 1 1 - s 1 0 * t 0 1)
    linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) (1 : ℂ) • (r 0 0 * hst 1 1 0 1) +
      (D : ℂ) • (hst 1 1 0 1 * r 0 0) +
      (-1 : ℂ) • (hsr 0 1 0 0 * t 1 1) +
      (1 : ℂ) • (hsr 1 1 0 0 * t 0 1) +
      (-1 : ℂ) • (hts 0 0 1 1 * r 0 1) +
      (-D/2 : ℂ) • (r 0 0 * hts 0 1 1 1) +
      (1 : ℂ) • (hts 1 0 0 1 * r 0 1) +
      (D/2 : ℂ) • (r 0 0 * hts 1 1 0 1) +
      (1 : ℂ) • (s 1 1 * hrt 0 0 0 1) +
      (-1 : ℂ) • (s 0 1 * hrt 0 0 1 1)
  · show (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r 1 0 = r 1 0 * (s 0 0 * t 1 1 - s 1 0 * t 0 1)
    linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) (1 : ℂ) • (hst 0 0 1 1 * r 1 0) +
      (1 : ℂ) • (r 1 0 * hst 1 0 0 1) +
      (-1 : ℂ) • (t 1 1 * hsr 1 0 0 0) +
      (1 : ℂ) • (t 1 0 * hsr 1 1 0 0) +
      (D/2 : ℂ) • (r 0 0 * hts 1 0 1 1) +
      (1/2 - D/2 : ℂ) • (hts 1 0 1 1 * r 0 0) +
      (-D/2 : ℂ) • (r 0 0 * hts 1 1 1 0) +
      (D/2 - 1/2 : ℂ) • (hts 1 1 1 0 * r 0 0) +
      (1 : ℂ) • (hrt 0 0 1 0 * s 1 1) +
      (-1 : ℂ) • (hrt 0 0 1 1 * s 1 0)
  · show (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r 1 1 = r 1 1 * (s 0 0 * t 1 1 - s 1 0 * t 0 1)
    linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) (D/2 : ℂ) • (r 1 0 * hst 0 1 1 1) +
      (1/2 : ℂ) • (r 1 1 * hst 1 0 0 1) +
      (-1/2 : ℂ) • (hst 1 0 0 1 * r 1 1) +
      (D/2 : ℂ) • (hst 1 0 1 1 * r 0 1) +
      (1/2 : ℂ) • (r 1 0 * hst 1 1 0 1) +
      (-1/2 : ℂ) • (hsr 0 1 1 0 * t 1 1) +
      (-1/2 : ℂ) • (t 1 1 * hsr 1 0 0 1) +
      (1/2 : ℂ) • (t 1 0 * hsr 1 1 0 1) +
      (1/2 : ℂ) • (hsr 1 1 1 0 * t 0 1) +
      (-1/2 : ℂ) • (hts 0 0 1 1 * r 1 1) +
      (D/4 : ℂ) • (hts 0 1 1 1 * r 1 0) +
      (D/4 : ℂ) • (r 0 1 * hts 1 0 1 1) +
      (1/4 : ℂ) • (hts 1 0 1 1 * r 0 1) +
      (1/2 : ℂ) • (hts 1 1 0 0 * r 1 1) +
      (-D/4 : ℂ) • (hts 1 1 0 1 * r 1 0) +
      (-D/4 : ℂ) • (r 0 1 * hts 1 1 1 0) +
      (-1/4 : ℂ) • (hts 1 1 1 0 * r 0 1) +
      (1/2 : ℂ) • (hrt 0 1 1 0 * s 1 1) +
      (-1/2 : ℂ) • (hrt 0 1 1 1 * s 1 0) +
      (1/2 : ℂ) • (s 1 1 * hrt 1 0 0 1) +
      (-1/2 : ℂ) • (s 0 1 * hrt 1 0 1 1)
end Formalism.FourierDecayAlt.P.Qx7
