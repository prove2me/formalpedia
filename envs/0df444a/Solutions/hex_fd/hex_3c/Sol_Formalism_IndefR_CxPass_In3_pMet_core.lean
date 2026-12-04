-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.pMet_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:23.532989+00:00
-- url     : https://prove2.me/submissions/e3c900a7-ade5-449c-b16a-6da41fdba373

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Theorems.hex_db.hex_02.Thm_Formalism_IndefR_CxPass_In3_wf_lv
import Theorems.hex_a2.hex_16.Thm_Formalism_IndefR_CxPass_In3_wf_g
import Theorems.hex_b5.hex_ed.Thm_Formalism_IndefR_CxPass_In3_Jm_parts
import Theorems.hex_27.hex_ad.Thm_Formalism_IndefR_CxPass_In3_quot_lv
import Theorems.hex_21.hex_c3.Thm_Formalism_IndefR_CxPass_In3_majorant_at_base_eq_inner
import Theorems.hex_e6.hex_95.Thm_Formalism_IndefR_CxPass_In3_majorant_at_base_eq_inner_of_package
import Theorems.hex_bf.hex_ea.Thm_Formalism_IndefR_CxPass_In3_nP_eq_card_lvP
import Theorems.hex_35.hex_06.Thm_Formalism_IndefR_CxPass_In_Jm_parts
import Theorems.hex_2e.hex_80.Thm_Formalism_IndefR_CxPass_In_majorant_at_base_eq_inner
import Theorems.hex_1a.hex_83.Thm_Formalism_IndefR_CxPass_In_majorant_at_base_eq_inner_of_package
import Theorems.hex_55.hex_68.Thm_Formalism_IndefR_CxPass_In_nP_eq_card_lvP
import Theorems.hex_18.hex_fd.Thm_Formalism_IndefR_CxPass_In_quot_lv
import Theorems.hex_84.hex_d7.Thm_Formalism_IndefR_CxPass_In_rowXE_map
import Theorems.hex_0b.hex_75.Thm_Formalism_IndefR_CxPass_In_wf_g
import Theorems.hex_54.hex_2c.Thm_Formalism_IndefR_CxPass_In_wf_lv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e9.hex_4f.Thm_P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution (hT : TransferS (K := K) (G := G) (Pl0 := Pl0)) (hsc : ∀ {n : ℕ}
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), 0 < c → ∀ (v : InfinitePlace K) (x y : Fin n → K),
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin n)) (Formalism.BranchingDeterminantCap.scaleFrame c X) v x y =
        (((c ^ 2)⁻¹ : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin n)) X v x y)
    (hJt : I.PJt) (hJ : I.PJ) : I.PMet := by
  intro s h b v x y
  have hcard : (0 : ℝ) < (Nat.card (I.lvP b) : ℝ) := by exact_mod_cast Nat.card_pos
  rw [hsc _ _ (Real.sqrt_pos.2 hcard), Real.sq_sqrt hcard.le]
  by_cases hv : v = I.A3.fam3.base3.v0
  · subst hv
    rw [majorant_at_base_eq_inner_of_package h b, majorant_at_base_eq_inner h, nP_eq_card_lvP h b]
    congr 1
    exact (congrArg₂ (fun a c => ⟪a, c⟫_ℂ) ((hJ s h b).1 x) ((hJ s h b).1 y)).symm
  · exact rowXE_map (lv (faceOf3 I.A3 I.P0 I.ψ0 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) b)
      (lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false) (wf_lv h b) (wf_g h) _
      (gramE_unit' I.X I.cr b (h.h2 b).1 (h.h4pos.2.2 b)) _
      (gramE_unit' (prin I.X) I.cg false h.h2g.1 (by show (0 : ℝ) < 1; norm_num)) I.X.κ h.h4pos.1
      (fun j p v => I.X.lam j I.A3.fam3.base3.μ0 p v) (fun j p v => h.h4pos.2.1 j _ p v) (I.Jm b)
      (fun p x hx => Jm_parts hJt h b p x hx) _ v hv (quot_lv hT hJt h b v) x y
end Formalism.IndefR.CxPass.In3
