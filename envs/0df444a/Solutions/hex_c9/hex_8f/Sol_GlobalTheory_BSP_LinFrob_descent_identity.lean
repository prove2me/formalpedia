-- Prove2me | solution 1 for GlobalTheory.BSP.LinFrob.descent_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:40.684046+00:00
-- url     : https://prove2.me/submissions/a40bca25-f4d3-44d0-87f9-ba15aefad47e

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizerStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LinFrob
open scoped Matrix
namespace GlobalTheory.BSP.LinFrob
theorem _root_.solution {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (Ap A'p Aq A'q ε φε : Matrix n n R)
    (Ep Eq cp cq : R) (a b : ℕ) (w : n → R) (h1 : A'p * Ap = Ep ^ b • 1) (h2 : Aq * A'q = Eq ^ b • 1)
    (h3 : Ap * A'p = Ep ^ b • 1) (hφ : Eq ^ a • (Ap * φε) = Ep ^ a • (ε * Aq)) (hT : cp * Ep = cq * Eq) :
    ((cp * Ep) ^ (a + b) * (Ep ^ a * cp ^ b)) • (A'p *ᵥ (ε *ᵥ w)) =
      φε *ᵥ (((cq * Eq) ^ (a + b) * (Eq ^ a * cq ^ b)) • (A'q *ᵥ w)) := by
  have e1 : Ap * ((Ep ^ a * cp ^ b) • (A'p * ε)) = (Ep ^ a * cp ^ b * Ep ^ b) • ε := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, h3, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have e2 : Ap * ((Eq ^ a * cq ^ b) • (φε * A'q)) = (cq ^ b * Ep ^ a * Eq ^ b) • ε := by
    have : Ap * ((Eq ^ a * cq ^ b) • (φε * A'q)) = cq ^ b • ((Eq ^ a • (Ap * φε)) * A'q) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm (Eq ^ a)]
    rw [this, hφ, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul,
      mul_assoc]
  have e3 : Ap * ((Ep ^ a * cp ^ b) • (A'p * ε) - (Eq ^ a * cq ^ b) • (φε * A'q)) = 0 := by
    rw [Matrix.mul_sub, e1, e2, ← sub_smul]
    have : Ep ^ a * cp ^ b * Ep ^ b - cq ^ b * Ep ^ a * Eq ^ b = Ep ^ a * ((cp * Ep) ^ b - (cq * Eq) ^ b) := by ring
    rw [this, hT, sub_self, mul_zero, zero_smul]
  have e4 : (cp * Ep) ^ (a + b) • ((Ep ^ a * cp ^ b) • (A'p * ε) - (Eq ^ a * cq ^ b) • (φε * A'q)) = 0 := by
    have : (cp * Ep) ^ (a + b) • ((Ep ^ a * cp ^ b) • (A'p * ε) - (Eq ^ a * cq ^ b) • (φε * A'q)) =
        (cp ^ (a + b) * Ep ^ a) • (A'p * (Ap * ((Ep ^ a * cp ^ b) • (A'p * ε) - (Eq ^ a * cq ^ b) • (φε * A'q)))) := by
      rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, smul_smul]; congr 1; ring
    rw [this, e3, Matrix.mul_zero, smul_zero]
  rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at e4
  have l1 : ((cp * Ep) ^ (a + b) * (Ep ^ a * cp ^ b)) • (A'p *ᵥ (ε *ᵥ w)) =
      (((cp * Ep) ^ (a + b) * (Ep ^ a * cp ^ b)) • (A'p * ε)) *ᵥ w := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have l2 : φε *ᵥ (((cq * Eq) ^ (a + b) * (Eq ^ a * cq ^ b)) • (A'q *ᵥ w)) =
      (((cp * Ep) ^ (a + b) * (Eq ^ a * cq ^ b)) • (φε * A'q)) *ᵥ w := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, hT]
  rw [l1, l2, e4]
end GlobalTheory.BSP.LinFrob
