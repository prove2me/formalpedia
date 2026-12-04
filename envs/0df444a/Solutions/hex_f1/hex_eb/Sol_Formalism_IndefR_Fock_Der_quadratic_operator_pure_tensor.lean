-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.quadratic_operator_pure_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:14:51.742665+00:00
-- url     : https://prove2.me/submissions/b8731774-91f6-4668-81c6-c7ad0ea668a7

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_77.hex_74.Thm_Formalism_IndefR_Fock_Der_pt_one
import Theorems.hex_63.hex_74.Thm_Formalism_IndefR_Fock_Der_pt_C_mul
import Theorems.hex_7d.hex_7a.Thm_Formalism_IndefR_Fock_Der_pt_X_mul
import Theorems.hex_1e.hex_61.Thm_Formalism_IndefR_Fock_Der_quadOp_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}
open Classical
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (h : IsCCR Sm aP aM) {v : Mx D m n → ℂ} (hv : v ∈ Sm) (τ : D.what₂.Tau)
    (sS BS XS : Matrix (Fin n) (Fin n) ℂ) (sT BT XT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ) :
    pureTensorL aP v (quadOp τ sS BS XS sT BT XT pS pT 1) = q1Op aP τ (nCoef sS BS XS sT BT XT pS pT) v := by
  have e : ∀ g : (Fin m × Fin n) × (Fin m × Fin n) → (Mx D m n → ℂ), ∑ p, g p = ∑ k, ∑ l, g (k, l) :=
    fun g => by rw [Fintype.sum_prod_type]
  rw [quadOp_one, map_sum, q1Op, e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, pt_C_mul, pt_X_mul h hv, ← mul_one (MvPolynomial.X ((τ, l.1, l.2) : FVar D m n)),
    pt_X_mul h hv, pt_one]
end Formalism.IndefR.Fock.Der
