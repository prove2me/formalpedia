-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:08.678415+00:00
-- url     : https://prove2.me/submissions/d02ad3e0-5eca-4ad9-9eee-817589dabdc6

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
import Theorems.hex_d3.hex_e6.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_eq_zero_of_mem_pow
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FreeHausdorff
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.InertiaEigenvalues.FreeHausdorff
theorem _root_.solution {O K : Type} [CommRing O] [NormedField K] [Algebra O K]
    [IsUnitBall O K] {l : ℕ} (hl : ‖(l : K)‖ < 1) : IsHausdorff (Ideal.span {(l : O)}) O := by
  refine ⟨fun x hx => eq_zero_of_mem_pow (K := K) hl fun n => ?_⟩
  have h := SModEq.sub_mem.1 (hx n)
  simpa [smul_eq_mul, Ideal.mul_top] using h
end GlobalTheory.InertiaEigenvalues.FreeHausdorff
