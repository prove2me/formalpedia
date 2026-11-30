-- Prove2me | solution 1 for Formalism.L2.DIV.ps_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:07:38.111591+00:00
-- url     : https://prove2.me/submissions/fbaddf4c-812a-495a-a657-f56b6261d57d

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open scoped MatrixOrder
namespace Formalism.L2.DIV
theorem _root_.solution {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, IsUnit B.det ∧ T = B * Bᴴ := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ T := Matrix.nonneg_iff_posSemidef.2 hT.posSemidef
  refine ⟨CFC.sqrt T, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro hz
    have hdet := hT.det_pos
    rw [← CFC.sqrt_mul_sqrt_self T h0, Matrix.det_mul, hz, zero_mul] at hdet
    exact lt_irrefl _ hdet
  · have hsa : (CFC.sqrt T)ᴴ = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq
    rw [hsa, CFC.sqrt_mul_sqrt_self T h0]
end Formalism.L2.DIV
