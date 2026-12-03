-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_keys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:23:58.619985+00:00
-- url     : https://prove2.me/submissions/2be05ceb-387d-41fa-9471-ce218aeb00d2

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_97.hex_65.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_comm
import Theorems.hex_f3.hex_5c.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_coord
import Theorems.hex_aa.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_gamma
import Theorems.hex_1a.hex_ab.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_gamma
import Theorems.hex_cf.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_P_mulB_of
import Theorems.hex_1d.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx6_Pb_mulB_of
import Theorems.hex_f0.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aC
import Theorems.hex_bc.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCb
import Theorems.hex_3b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCi
import Theorems.hex_05.hex_6b.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCbi
import Theorems.hex_da.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_block00_eq_full_minor
import Theorems.hex_e8.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_gauge
import Theorems.hex_85.hex_e1.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_Mdim
import Theorems.hex_a6.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC_succ
import Theorems.hex_1d.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx6_bordered_first_column_expansion
import Theorems.hex_cb.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_bordered_last_column_expansion
import Theorems.hex_76.hex_6c.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_second_order_expansion
import Theorems.hex_9b.hex_2b.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_tB_comm
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "mm" => mulB E l.succ (ho1 l hD)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution :
    mm (aG k l) * capelliDetSecondFactorOrder E l hD z z' uu =
      (bTss E l hD Y * (tt 0 0 * bTee E l hD Y + tt 0 1 * mm (aCi k l)) +
        mm (aCbi k l) * (tt 1 0 * bTee E l hD Y + tt 1 1 * mm (aCi k l))) * mm (aG k l) ∧
    mm (aG k l) * -(mm (aC k l) * borderedMinorLastColumn E l hD z z' (uu - 1)) =
      (bTss E l hD Y * (tt 0 0 * -mm (aC k l) + tt 0 1 * 0) +
        mm (aCbi k l) * (tt 1 0 * -mm (aC k l) + tt 1 1 * 0)) * mm (aG k l) ∧
    mm (aG k l) * -(mm (aCb k l) * bE1 E l hD z z' uu) =
      (-mm (aCb k l) * (tt 0 0 * bTee E l hD Y + tt 0 1 * mm (aCi k l)) +
        0 * (tt 1 0 * bTee E l hD Y + tt 1 1 * mm (aCi k l))) * mm (aG k l) ∧
    mm (aG k l) * (mm (aC k l) * (mm (aCb k l) * mB E l.succ (ho1 l hD) id id (uu - 1))) =
      (-mm (aCb k l) * (tt 0 0 * -mm (aC k l) + tt 0 1 * 0) +
        0 * (tt 1 0 * -mm (aC k l) + tt 1 1 * 0)) * mm (aG k l) := by
  have eP : uu = Y + ((mdim k r l.succ : ℂ) + 1) / 2 := stp_uC l Y
  have eM : uu - (mdim k r l.succ : ℂ) - 1 = Y - ((mdim k r l.succ : ℂ) + 1) / 2 := by
    rw [eP]
    ring
  have gP := P_mulB_of (E := E) (ho1 l hD) l (sf_aG (L := l.succ) l) (((mdim k r l.succ : ℂ) + 1) / 2)
    (fun c hc _ => by
      rw [← stp_Mdim l]
      exact pOp_gamma l hc _)
  have gPb := Pb_mulB_of (E := E) (ho1 l hD) l (sf_aG (L := l.succ) l) (((mdim k r l.succ : ℂ) + 1) / 2)
    (fun c hc _ => by
      rw [← stp_Mdim l]
      exact pbOp_gamma l hc _)
  have cPb := Pb_mulB_of (E := E) (ho1 l hD) l (sf_aC (L := l.succ) l) 0 (fun c hc _ => by
    rw [zero_mul]
    exact pbOp_coord l hc)
  rw [zero_smul, add_zero] at cPb
  have mc := fun {a a' : Fn k r ℂ} ha ha' => mulB_comm (E := E) (L := l.succ) (a := a) (a' := a') (ho1 l hD) ha ha'
  have tG : ∀ a b, Commute (mm (aG k l)) (tt a b) := fun a b =>
    stp_tB_comm hD Y a b (α := fun c => ((‖c l‖ ^ (Mdim k r l - 1) : ℝ) : ℂ)) (sf_aG l)
  have tC : ∀ a b, Commute (mm (aC k l)) (tt a b) := fun a b => stp_tB_comm hD Y a b (α := fun c => c l) (sf_aC l)
  have tI : ∀ a b, Commute (mm (aCi k l)) (tt a b) := fun a b =>
    stp_tB_comm hD Y a b (α := fun c => (c l)⁻¹) (sf_aCi l)
  rw [capelli_second_order_expansion, bordered_last_column_expansion, bordered_first_column_expansion, stp_uC_succ, ← capelli_block00_eq_full_minor (ho1 l hD) z z' Y, eM, eP]
  exact stp_gauge _ _ _ _ _ _ _ _ _ _ _ Y _ gP gPb
    (mc (sf_aG l) (sf_aC l)) (mc (sf_aG l) (sf_aCi l)) (mc (sf_aG l) (sf_aCb l)) (mc (sf_aG l) (sf_aCbi l))
    (tG 0 0) (tG 0 1) (tG 1 0) (tG 1 1) (tC 0 0) (tC 1 0) (tI 0 1) (tI 1 1)
    cPb.symm (mc (sf_aC l) (sf_aCbi l)) (mc (sf_aC l) (sf_aCb l)) (mc (sf_aCi l) (sf_aCbi l))
end Formalism.FourierDecayAlt.P.Qx6
