-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.hat_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:58.676909+00:00
-- url     : https://prove2.me/submissions/663e735c-37ca-4344-a1bc-2d73293ba579

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_7f.hex_af.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cG
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_dc.hex_24.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrbi
import Theorems.hex_7e.hex_da.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDri
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi
import Theorems.hex_43.hex_74.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_clF
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_15.hex_1e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mA
import Theorems.hex_81.hex_e5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mAv
import Theorems.hex_15.hex_70.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mR
import Theorems.hex_f9.hex_94.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mRv
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi
import Theorems.hex_26.hex_69.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Dr
import Theorems.hex_72.hex_ad.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Drb
import Theorems.hex_05.hex_65.Thm_Formalism_FourierDecayAlt_P_RuleGD_p_Dr
import Theorems.hex_8b.hex_f3.Thm_Formalism_FourierDecayAlt_P_RuleGD_pb_Drb
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_7a.hex_2e.Thm_Formalism_FourierDecayAlt_P_gaugeConjugation
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_2d.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_b_49eb7baf2e25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (X : A) (hX : X ∈ hats L) : ∃ X' ∈ hats L, X * L.G = L.G * X' := by
  have cGi : L.GGi * L.Drbi * L.Dri ∈ Subring.closure L.fns :=
    Subring.mul_mem _ (Subring.mul_mem _ (cGGi L) (cDrbi L)) (cDri L)
  have h1 : L.G * (L.GGi * L.Drbi * L.Dri) = 1 := by
    calc L.G * (L.GGi * L.Drbi * L.Dri) = L.Dr * (L.Drb * (L.GG * L.GGi) * L.Drbi) * L.Dri := by
          simp only [LevelData.G, mul_assoc]
      _ = 1 := by rw [L.GG_GGi, mul_one, Drb_Drbi, mul_one, Dr_Dri]
  have h2 : (L.GGi * L.Drbi * L.Dri) * L.G = 1 := by rw [(cl_comm L cGi (cG L)).eq, h1]
  have key : ∀ (Z : A) (a b c : A), Z * L.Dr = L.Dr * Z + a * L.Dr → Z * L.Drb = L.Drb * Z + b * L.Drb →
      Z * L.GG = L.GG * Z + c * L.GG → a ∈ Subring.closure L.fns → b ∈ Subring.closure L.fns →
      c ∈ Subring.closure L.fns → Z * L.G = L.G * Z + (a + b + c) * L.G := by
    intro Z a b c ha hb hc ma mb mc
    have e1 := (cl_comm L (cDr L) mb).eq
    have e2 := (cl_comm L (Subring.mul_mem _ (cDr L) (cDrb L)) mc).eq
    calc Z * L.G = (Z * L.Dr) * L.Drb * L.GG := by simp only [LevelData.G, mul_assoc]
      _ = L.Dr * (Z * L.Drb) * L.GG + a * L.G := by rw [ha]; simp only [LevelData.G, add_mul, mul_assoc]
      _ = L.Dr * L.Drb * (Z * L.GG) + (L.Dr * b) * L.Drb * L.GG + a * L.G := by
          rw [hb]; simp only [add_mul, mul_add, mul_assoc]
      _ = L.G * Z + (L.Dr * L.Drb * c) * L.GG + b * L.G + a * L.G := by
          rw [hc, e1]; simp only [LevelData.G, mul_add, mul_assoc]
      _ = _ := by rw [e2]; simp only [LevelData.G, add_mul, mul_assoc]; abel
  have z := (Subring.closure L.fns).zero_mem
  have o := (Subring.closure L.fns).one_mem
  have hG := gaugeConjugation A r L 1 L.G _ h1 h2 (fun x hx => (cl_comm L (clF L hx) (cG L)).eq)
    (fun l => by
      rw [key (L.p l) 1 0 0 (p_Dr L l) (by rw [zero_mul, add_zero]; exact comm_Drb L (L.p_cb l))
        (by rw [zero_mul, add_zero]; exact L.p_GG l) o z z]; simp)
    (fun l => by
      rw [key (L.pb l) 0 1 0 (by rw [zero_mul, add_zero]; exact comm_Dr L (L.pb_c l)) (pb_Drb L l)
        (by rw [zero_mul, add_zero]; exact L.pb_GG l) z o z]; simp)
    (by
      rw [key L.nab 0 0 (L.ζb * L.GGi) (by rw [zero_mul, add_zero]; exact comm_Dr L L.nab_c)
        (by rw [zero_mul, add_zero]; exact comm_Drb L L.nab_cb)
        (by rw [mul_assoc, L.GGi_GG, mul_one]; exact L.nab_GG) z z (Subring.mul_mem _ (cζb L) (cGGi L))]; simp)
    (by
      rw [key L.nabs 0 0 (-(L.ζ * L.GGi)) (by rw [zero_mul, add_zero]; exact comm_Dr L L.nabs_c)
        (by rw [zero_mul, add_zero]; exact comm_Drb L L.nabs_cb)
        (by rw [neg_mul, mul_assoc, L.GGi_GG, mul_one, ← sub_eq_add_neg]; exact L.nabs_GG) z z
        (Subring.neg_mem _ (Subring.mul_mem _ (cζ L) (cGGi L)))]; simp [sub_eq_add_neg])
  have fin : ∀ {Z Z' : A}, L.GGi * L.Drbi * L.Dri * Z * L.G = Z' → Z * L.G = L.G * Z' := fun {Z Z'} h => by
    rw [← h, ← mul_assoc, ← mul_assoc, h1, one_mul]
  rcases hX with (((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · exact ⟨_, mA _, fin (hG y).1⟩
  · exact ⟨_, mR _, fin (hG y).2.1⟩
  · exact ⟨_, mAv _, fin (hG y).2.2.1⟩
  · exact ⟨_, mRv _, fin (hG y).2.2.2⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
