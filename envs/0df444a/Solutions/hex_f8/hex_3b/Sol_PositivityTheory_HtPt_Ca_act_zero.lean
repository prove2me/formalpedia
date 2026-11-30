-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.act_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:07:16.744908+00:00
-- url     : https://prove2.me/submissions/e7ac2fdf-0a42-4bdc-b45d-f65bc9a5f0b5

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_ad.hex_f6.Thm_PositivityTheory_HtPt_Ca_ZZa
import Theorems.hex_0d.hex_39.Thm_PositivityTheory_HtPt_Ca_ZZb
import Theorems.hex_79.hex_db.Thm_PositivityTheory_HtPt_Ca_act_zero_eq
import Theorems.hex_22.hex_a8.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_zero
import Theorems.hex_8b.hex_87.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_one
import Theorems.hex_0f.hex_21.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_two
import Theorems.hex_e7.hex_32.Thm_PositivityTheory_HtPt_Ca_axOne_prod
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_11.hex_a1.Thm_PositivityTheory_HtPt_Ca_Z_comp1
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_HtPt_Ca_Z_zero
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_8a.hex_38.Thm_PositivityTheory_HtPt_Ca_evalPoints_comp
import Theorems.hex_ec.hex_fd.Thm_PositivityTheory_HtPt_Ca_evalPoints_coordinatePoint
import Theorems.hex_dd.hex_16.Thm_PositivityTheory_HtPt_Ca_germComp1_zero_of_noConstantCoeff
import Theorems.hex_52.hex_81.Thm_PositivityTheory_HtPt_Ca_zero_constant_triple
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), B.A.act 0 = 0 ∧ (∀ n : ℕ, B.A.act ((n + 1 : ℕ) : O) = B.G.add (B.A.act (n : O)) (pt R d 0)) ∧ (∀ a b, comp1 (B.A.act a) (B.A.act b) = comp1 (B.A.act b) (B.A.act a)) ∧ ∀ n, AxOne (pow1 B n) ∧ AxOne (pow2 B n) := by
  intro R _ d O _ _ B
  refine ⟨act_zero_eq B, fun n => ?_, fun a b => ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_succ, B.A.add_act, B.A.one_act]
  · rw [← B.A.mul_act, ← B.A.mul_act, mul_comm]
  · unfold GlobalTheory.CompanionTheory.Ar.Conj.pow1
    apply axOne_prod
    intro k
    have hφ : Z (B.A.act (k : O)) := B.A.const _
    have ha : ZZ (![comp1 (B.A.act (k : O)) (pt R d 0), pt R d 0, pt R d 1] : Fin 3 → Pt R 2 d) :=
      zero_constant_triple (Z_comp1 hφ (Z_pt 0)) (Z_pt 0) (Z_pt 1)
    constructor
    · rw [ev_ev ha ZZa]
      convert eval3_axiom_zero B.cocycleLeft_zero_fst (Z_zero (n := 1)) (Z_pt (R := R) (d := d) (n := 1) 0) using 2
      funext j
      fin_cases j <;> simp [evalPoints_comp ZZa, evalPoints_coordinatePoint ZZa, germComp1_zero_of_noConstantCoeff hφ, Z_pt]
    · rw [ev_ev ha ZZb]
      convert eval3_axiom_two B.cocycleLeft_zero_thd (Z_comp1 hφ (Z_pt (R := R) (d := d) (n := 1) 0))
        (Z_pt (R := R) (d := d) (n := 1) 0) using 2
      funext j
      fin_cases j <;> simp [evalPoints_comp ZZb, evalPoints_coordinatePoint ZZb, Z_pt]
  · unfold GlobalTheory.CompanionTheory.Ar.Conj.pow2
    apply axOne_prod
    intro k
    have hφ : Z (B.A.act (k : O)) := B.A.const _
    have ha : ZZ (![pt R d 0, comp1 (B.A.act (k : O)) (pt R d 1), pt R d 1] : Fin 3 → Pt R 2 d) :=
      zero_constant_triple (Z_pt 0) (Z_comp1 hφ (Z_pt 1)) (Z_pt 1)
    constructor
    · rw [ev_ev ha ZZa]
      convert eval3_axiom_zero B.cocycleRight_zero_fst (Z_comp1 hφ (Z_pt (R := R) (d := d) (n := 1) 0))
        (Z_pt (R := R) (d := d) (n := 1) 0) using 2
      funext j
      fin_cases j <;> simp [evalPoints_comp ZZa, evalPoints_coordinatePoint ZZa, Z_pt]
    · rw [ev_ev ha ZZb]
      convert eval3_axiom_one B.cocycleRight_zero_snd (Z_pt (R := R) (d := d) (n := 1) 0) (Z_zero (n := 1)) using 2
      funext j
      fin_cases j <;> simp [evalPoints_comp ZZb, evalPoints_coordinatePoint ZZb, germComp1_zero_of_noConstantCoeff hφ, Z_pt]
end PositivityTheory.HtPt.Ca
