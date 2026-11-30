-- Prove2me | solution 1 for MassDataIdxStIm.det_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:21.108714+00:00
-- url     : https://prove2.me/submissions/4a1a4102-4a9c-4020-8b4d-5d9e4519fc5e

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {A : Type} [CommRing A] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution {x : Matrix (Idx r k) (Idx r k) A} (h11 : IsUpUni (b11 x)) (h33 : IsUpUni (b33 x))
    (h21 : b21 x = 0) (h31 : b31 x = 0) (h32 : b32 x = 0) (h : Matrix (Fin k) (Fin k) A)
    (h22 : b22 x = midEmb h) : x.det = h.det := by
  have e1 : x.toBlocks₂₁ = 0 := by
    ext (i | i) j
    · exact congrFun (congrFun h21 i) j
    · exact congrFun (congrFun h31 i) j
  have e2 : x.toBlocks₂₂.toBlocks₂₁ = 0 := by
    ext i j
    exact congrFun (congrFun h32 i) j
  have d1 : x.toBlocks₁₁.det = 1 := isUpUni_det _ h11
  have d3 : x.toBlocks₂₂.toBlocks₂₂.det = 1 := isUpUni_det _ h33
  have d2 : x.toBlocks₂₂.toBlocks₁₁ = midEmb h := h22
  rw [← Matrix.fromBlocks_toBlocks x, e1, Matrix.det_fromBlocks_zero₂₁, d1, one_mul,
    ← Matrix.fromBlocks_toBlocks x.toBlocks₂₂, e2, Matrix.det_fromBlocks_zero₂₁, d3, mul_one, d2,
    midEmb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
end MassDataIdxStIm
