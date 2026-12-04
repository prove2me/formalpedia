-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.combined_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:47:20.784479+00:00
-- url     : https://prove2.me/submissions/5cb22271-97cc-4b00-ba26-27681f9ac4b9

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_b7.hex_c9.Thm_Formalism_L2_KerInert_RepComb_kerTh_expand
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_KerInert_RepComb_eqAt_refl
import Theorems.hex_a6.hex_37.Thm_Formalism_InvariantFactorPaths_G7_CSym_sum_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_67.hex_e8.Thm_Formalism_L2_KerInert_power_series_linearity
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution : CombKer := by
  intro D cc δ B χ a b SS cl N N' Ξ p _ lam hA hC hT hG
  classical
  let P := ptsX cc δ SS cl N N' ×ˢ ptsB cc δ SS cl N N'
  let eqv := P.equivFin
  let pt : Fin P.card → TaylorLogMetric.VC D a b := fun k => (eqv.symm k).1.1 + (eqv.symm k).1.2
  let cf : Fin P.card → ℂ := fun k => kerCoef cc δ SS cl N N' Ξ (eqv.symm k).1.1 (eqv.symm k).1.2
  have hmem : ∀ k, (eqv.symm k).1.1 ∈ ptsX cc δ SS cl N N' ∧ (eqv.symm k).1.2 ∈ ptsB cc δ SS cl N N' :=
    fun k => Finset.mem_product.1 (eqv.symm k).2
  have hfun : Formalism.L2.PairingIndexBounds.F.kerTh B χ SS cl N N' Ξ =
      fun z => ∑ k, cf k * TaylorLogMetric.U D B.tor (pt k) (B.eNat χ a b N N') z := by
    funext z
    rw [kerTh_expand, ← Finset.sum_product' (f := fun x y =>
      kerCoef cc δ SS cl N N' Ξ x y * TaylorLogMetric.U D B.tor (x + y) (B.eNat χ a b N N') z), ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp eqv.symm (fun q : P =>
      kerCoef cc δ SS cl N N' Ξ q.1.1 q.1.2 * TaylorLogMetric.U D B.tor (q.1.1 + q.1.2) (B.eNat χ a b N N') z)).symm
  have htors : ∀ k, TaylorLogMetric.TorsPrime D p (TaylorLogMetric.La D B.tor N N') (pt k) := fun k => hT _ (hmem k).1 _ (hmem k).2
  have hlin := power_series_linearity D p lam a b P.card cf (fun k => TaylorLogMetric.U D B.tor (pt k) (B.eNat χ a b N N'))
    (fun k => (hC _ (hmem k).1 _ (hmem k).2).1) (fun k => hG _ (htors k))
  refine ⟨P.card, fun k => TaylorLogMetric.lamC lam (cf k), pt, fun _ => N, fun _ => N',
    fun k => (hC _ (hmem k).1 _ (hmem k).2).2, htors, fun _ => ⟨hA, eqAt_refl p N, eqAt_refl p N'⟩, ?_⟩
  show TaylorLogMetric.pSer D lam (Formalism.L2.PairingIndexBounds.F.kerTh B χ SS cl N N' Ξ) = _
  rw [hfun]
  exact hlin
end Formalism.L2.KerInert.RepComb
