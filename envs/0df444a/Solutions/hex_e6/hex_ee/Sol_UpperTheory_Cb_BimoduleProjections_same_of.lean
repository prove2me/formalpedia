-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.same_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:01.436589+00:00
-- url     : https://prove2.me/submissions/644f8fb8-16b5-4db5-9394-a8135ec7d2b0

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_50.hex_1d.Thm_UpperTheory_Cb_BimoduleProjections_sq_zero
import Theorems.hex_49.hex_92.Thm_UpperTheory_Cb_BimoduleProjections_sq_bij
import Theorems.hex_e1.hex_a2.Thm_UpperTheory_Cb_BimoduleProjections_sub_iff
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
import Theorems.hex_c0.hex_dc.Thm_UpperTheory_Cb_BimoduleProjections_fib_snd
import Theorems.hex_eb.hex_31.Thm_UpperTheory_Cb_BimoduleProjections_eqv_bm
import Theorems.hex_8f.hex_b6.Thm_UpperTheory_Cb_BimoduleProjections_eqv_base
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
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


attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {q : ℕ} {i : ℤ} {B Y0 Y1 S S' : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (t : S ⟶ B) (a : S' ⟶ S)
    (h0 : Eqv _ (sch.map (pullback.fst (pullback.snd p t) a)) (tw q i))
    (h1 : Eqv _ (sch.map (pullback.fst (pullback.snd (g ≫ p) t) a)) (tw q i))
    (h2 : Eqv _ (sch.map (pullback.fst (𝟙 S) a)) (tw q i)) : Same q i p g t (a ≫ t) := by
  have e0 := eqv_bm p t a h0
  have e1 := eqv_bm (g ≫ p) t a h1
  have e2 := eqv_base a h2
  refine ⟨fun m => sub_iff q i m _ (e0 m), fun m => ?_, ?_⟩
  · refine sq_zero q i m (bm (g ≫ p) t a) (bm p t a) _ _ ?_ (e1 m) (e0 m)
    apply pullback.hom_ext
    · simp only [Category.assoc, fib_fst, bm_fst, bm_fst_assoc]
    · simp only [Category.assoc, fib_snd, bm_snd, fib_snd_assoc]
  · exact sq_bij q i 0 (bm (g ≫ p) t a) a _ _ (bm_snd _ _ _) (e1 0) (e2 0)
end UpperTheory.Cb.BimoduleProjections
