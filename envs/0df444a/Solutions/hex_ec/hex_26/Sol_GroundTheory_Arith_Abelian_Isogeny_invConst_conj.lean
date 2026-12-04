-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.invConst_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:24.365299+00:00
-- url     : https://prove2.me/submissions/c150890a-3d83-4f65-8825-41e355436834

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Theorems.hex_82.hex_12.Thm_GroundTheory_Arith_Abelian_Isogeny_invConst_congr
import Theorems.hex_24.hex_46.Thm_GroundTheory_Global_invConst_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
open GroundTheory GroundTheory.Global
variable {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {W W' : WeierstrassCurve L} [W.IsElliptic]
  [W'.IsElliptic]
omit [CharZero L]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (g : ℂ ≃ₐ[L] ℂ)
    (ψ : Isogeny (W.baseChange ℂ) (W'.baseChange ℂ)) : invConst (ψ.conj g) = g (invConst ψ) := by
  rw [Isogeny.conj, Isogeny.mapOf, Isogeny.invConst_congr, invConst_map]
  rfl
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
