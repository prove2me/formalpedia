-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:49.359686+00:00
-- url     : https://prove2.me/submissions/969aee24-2e2f-4700-8c26-ecead88c5246

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_8f.hex_c8.Def_Development_EtaleCohomology_KummerTheory_CupAWCut
import Theorems.hex_0c.hex_fc.Thm_LateralTheory_KummerTheory_AW_ev_delta
import Theorems.hex_c6.hex_43.Thm_LateralTheory_KummerTheory_AW_d_pr
import Theorems.hex_5d.hex_fb.Thm_LateralTheory_KummerTheory_AW_aw_eq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b3.hex_53.Thm_LateralTheory_KummerTheory_AW_bd_aw
import Theorems.hex_20.hex_5c.Thm_LateralTheory_KummerTheory_AW_bd_congr
import Theorems.hex_bc.hex_5f.Thm_LateralTheory_KummerTheory_AW_ev_add
import Theorems.hex_15.hex_6f.Thm_LateralTheory_KummerTheory_AW_ev_ext
import Theorems.hex_03.hex_f7.Thm_LateralTheory_KummerTheory_AW_ev_units_smul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R] {E : Spc} {I J K : Cx R} {n m k : ℤ} {U : Scheme.{0}}
variable (μ : Pair I J K) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution : LateralTheory.EtaleFoundations.cupflip_aw_leibniz := by
  intro R _ I J K μ E n m k hk α β γ γ₁ γ₂ h h1 h2
  refine ev_ext _ _ fun M w' hw' U x => ?_
  obtain ⟨w, rfl⟩ : ∃ w, w' = w + 1 := ⟨w' - 1, by omega⟩
  have hw : -(M : ℤ) + k = w := by omega
  have hb : bd (ev0 γ (w + 1) U) M x = _ :=
    (bd_congr (fun N y e => by rw [ev0, dif_pos (by omega), aw_eq h]) x).trans
      (bd_aw (pr μ α β (w + 1) U) (fun p => (((m * p).negOnePow : ℤˣ) : ℤ))
        (fun p => ((m.negOnePow * (m * p).negOnePow : ℤˣ) : ℤ)) (fun p => by
          push_cast
          rw [mul_add, mul_one, Int.negOnePow_add]
          rcases Int.units_eq_one_or m.negOnePow with e | e <;> simp [e]) M x)
  rw [ev_delta rfl γ M w _ hw, ev_add, ev_units_smul, aw_eq h, aw_eq h1, aw_eq h2, hb, Sec.map, map_sum,
    Units.smul_def, Units.smul_def, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := p.2
  have hd := d_pr μ α β (w := w) (p := p) (q := M - p) (by omega) (x.sub 0 p (by omega)) (x.sub p (M - p) (by omega))
  rw [Sec.map] at hd
  rw [map_zsmul, hd]
  have e : (-1 : ℤ) ^ (p : ℕ) = ((((p : ℕ) : ℤ).negOnePow : ℤˣ) : ℤ) := by simp [Int.coe_negOnePow_natCast]
  rw [e, ← hk, add_mul, one_mul]
  simp only [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one]
  generalize (m * (p : ℕ)).negOnePow = c
  generalize ((p : ℕ) : ℤ).negOnePow = d
  generalize n.negOnePow = a
  rcases Int.units_eq_one_or m.negOnePow with e | e <;> rw [e] <;> push_cast <;> module
end LateralTheory.KummerTheory.AW
