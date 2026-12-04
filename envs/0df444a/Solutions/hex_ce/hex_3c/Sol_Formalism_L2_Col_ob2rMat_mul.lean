-- Prove2me | solution 1 for Formalism.L2.Col.ob2rMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:58:55.197137+00:00
-- url     : https://prove2.me/submissions/3df6df6b-966e-4581-815c-726962737414

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Col_residue_linearEquiv_apply_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (φ ψ : (Fin N → k) ≃ₗ[k] (Fin N → k)) : ob2rMat (φ * ψ) = ob2rMat φ * ob2rMat ψ := by
  ext l s
  rw [Matrix.mul_apply]
  unfold ob2rMat
  rw [show (φ * ψ) (Pi.single s 1) = φ (ψ (Pi.single s 1)) from rfl, residue_linearEquiv_apply_eq_sum φ]
end Formalism.L2.Col
