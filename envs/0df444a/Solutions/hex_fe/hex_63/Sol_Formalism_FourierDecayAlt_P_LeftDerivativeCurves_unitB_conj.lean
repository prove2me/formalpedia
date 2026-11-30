-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftDerivativeCurves.unitB_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:34:39.475055+00:00
-- url     : https://prove2.me/submissions/8e06e6bd-7eff-46b8-82b5-b2ccc674b5a9

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Theorems.hex_c8.hex_bb.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_unitary_inv_conjTranspose_hermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LeftDerivativeCurves
open Qx2 (Good)
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
namespace Formalism.FourierDecayAlt.P.LeftDerivativeCurves
theorem _root_.solution {m : ℕ} {g : Mx k r} (hg : g ∈ UH (Hpk k r)) (Bs : Fin m → Fin (2 * r + k + 1) → ℂ)
    (a b : Fin m) :
    unitB (Hpk k r) (fun a => g⁻¹ *ᵥ Bs a) a b = g⁻¹ * unitB (Hpk k r) Bs a b * g := by
  have hw : ∀ q, herm (Hpk k r) (bvec q) (g⁻¹ *ᵥ Bs b) = ((star (Bs b) ᵥ* Hpk k r) ᵥ* g) q := by
    intro q
    unfold herm
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, unitary_inv_conjTranspose_hermitian hg, ← Matrix.vecMul_vecMul]
    simp [bvec]
  have hw0 : ∀ q, herm (Hpk k r) (bvec q) (Bs b) = (star (Bs b) ᵥ* Hpk k r) q := by
    intro q
    unfold herm
    rw [Matrix.dotProduct_mulVec]
    simp [bvec]
  ext p q
  set w := star (Bs b) ᵥ* Hpk k r with hwdef
  simp only [unitB, Matrix.of_apply, hw, hw0, Matrix.mul_apply]
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Formalism.FourierDecayAlt.P.LeftDerivativeCurves
