-- Prove2me | solution 1 for GlobalTheory.Proof.TensorMapDescent.eq_zero_of_fockB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:20.859158+00:00
-- url     : https://prove2.me/submissions/1a916e6a-ed72-48d3-9efc-85758f0adf4b

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_58.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OnePlaceBranchStatement
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_53.hex_79.Thm_Formalism_L2_DIV_pairB_apply
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TensorMapDescent
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.Proof.TensorMapDescent
theorem _root_.solution [CharZero K] (sg : ι → DomWeight n) (x : VV K sg)
    (h : ∀ i, fockB (bVVfun K sg i) (x : Pol K ι n) = 0) : x = 0 := by
  refine (pairingBNondegenerate_holds K ι n sg).2 x fun y => ?_
  have : (pairBK sg).flip x = 0 := by
    refine (bVV K sg).ext fun i => ?_
    rw [LinearMap.flip_apply, pairBK_apply, pairB_apply, bVV_coe, h i, mul_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun this y
end GlobalTheory.Proof.TensorMapDescent
