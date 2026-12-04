-- Prove2me | solution 1 for GlobalTheory.Vert.symQ_linearMap_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:04:56.696675+00:00
-- url     : https://prove2.me/submissions/07715b07-390c-4234-8905-9227136dcd88

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_5d.hex_5b.Thm_GlobalTheory_Vert_span_prod_symOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
namespace GlobalTheory.Vert
theorem _root_.solution {N : Type*} [AddCommGroup N] [Module ℚ N] {l l' : SymQ G →ₗ[ℚ] N}
    (h : ∀ (n : ℕ) (g : Fin n → G), l (∏ i, symOf (g i)) = l' (∏ i, symOf (g i))) : l = l' := by
  refine LinearMap.ext_on_range span_prod_symOf fun s => ?_
  induction s using Quotient.inductionOn with
  | h s =>
    have := h s.length s.get
    rwa [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get] at this
end GlobalTheory.Vert
