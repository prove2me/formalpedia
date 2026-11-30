-- Prove2me | solution 1 for GlobalTheory.Ex.TorsDesc.s_mem_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:46:03.902058+00:00
-- url     : https://prove2.me/submissions/fb28b29f-b0f6-47d7-9c27-c4595ff05ec6

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_21.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescentSubring
import Definitions.hex_aa.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionClassesDescendFiniteAlgebra
import Theorems.hex_cc.hex_73.Thm_GlobalTheory_Ex_NumD_Gt_pow_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.TorsDesc
namespace GlobalTheory.Ex.TorsDesc
theorem _root_.solution {F : Type} [CommRing F] (N : NumD F) (U : Subgroup Fˣ)
    (hθ : ∀ x y u, N.θ x y u ∈ U) (hψ : ∀ χ, N.ψ χ ∈ U) {k : ℕ} (hU : ∀ u : Fˣ, u ^ k ∈ U → u ∈ U) (p : N.QT k)
    (χ : N.X) : p.1.2.s χ ∈ U := by
  refine hU _ ?_
  rw [← NumD.Gt.pow_s, N.mem_QT.1 p.2, NumD.io_s]
  exact U.mul_mem (U.div_mem (U.div_mem (hψ _) (hψ _)) (hψ _)) (U.prod_mem fun _ _ => hθ _ _ _)
end GlobalTheory.Ex.TorsDesc
