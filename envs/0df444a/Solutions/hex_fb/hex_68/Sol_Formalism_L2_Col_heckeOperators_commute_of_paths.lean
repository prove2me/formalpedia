-- Prove2me | solution 1 for Formalism.L2.Col.heckeOperators_commute_of_paths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:32:43.143199+00:00
-- url     : https://prove2.me/submissions/c94ebcf7-5e48-493c-b404-03ca35102bf5

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_double_sum_eq_of_filter_card
import Theorems.hex_5e.hex_34.Thm_Formalism_L2_Col_card_filter_neighbours_eq_paths
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_fa.Thm_Formalism_L2_Col_LocOp_ofNbr_op_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (P Q : Ideal (𝓞 E)) (i j : ℕ)
    (h : ∀ d f : DecoSet E n ST SG, decorationPathCount P Q i j d f = decorationPathCount Q P j i d f) :
    Commute (heckeD c P i).op (heckeD c Q j).op := by
  classical
  refine LinearMap.ext fun φ => Subtype.ext (funext fun d => ?_)
  show (((heckeD c P i).op ((heckeD c Q j).op φ) : S.EqFun) : S.D → S.V) d =
    (((heckeD c Q j).op ((heckeD c P i).op φ) : S.EqFun) : S.D → S.V) d
  simp only [heckeD, LocOp.ofNbr_op_apply, LinearMap.id_apply]
  refine double_sum_eq_of_filter_card _ _ _ _ _ fun f => ?_
  rw [card_filter_neighbours_eq_paths, card_filter_neighbours_eq_paths, h]
end Formalism.L2.Col
