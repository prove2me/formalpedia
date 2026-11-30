-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.expands_rowSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:17:03.274482+00:00
-- url     : https://prove2.me/submissions/c836de7e-a3d5-4605-b83f-fd8da6c0cd56

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Theorems.hex_2b.hex_d6.Thm_GlobalTheory_WeylTensorSubst_antiOf_antitone
import Theorems.hex_71.hex_02.Thm_GlobalTheory_WeylTensorSubst_weyl_eq_antiOf
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_WeylTensorSubst_expands_zero
import Theorems.hex_61.hex_81.Thm_GlobalTheory_WeylTensorSubst_expands_add
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_WeylTensorSubst_expands_smul
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_c2.hex_d5.Thm_GlobalTheory_WeylRowAll_rowAct_mem_weyl_square
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylTensorSubst
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
namespace GlobalTheory.WeylTensorSubst
theorem _root_.solution (ν : Fin N → ℕ) (g : Matrix (Fin N) (Fin N) ℂ_[p]) (hg : ∀ a b, ‖g a b‖ ≤ 1)
    {f : MvPolynomial (Fin N × Fin N) ℤ} (hf : f ∈ WeylLatticeDuality.weyl ℤ N N le_rfl ν) :
    Expands ν (fun y => ev f (g * y)) := by
  let O := ball p
  let M : Matrix (Fin N) (Fin N) O := fun a b => ⟨g a b, hg a b⟩
  have hsub : O.subtype.comp (Int.castRingHom O) = Int.castRingHom ℂ_[p] := RingHom.ext_int _ _
  rw [weyl_eq_antiOf] at hf

  have h1 : map (Int.castRingHom O) f ∈ Formalism.GradedWeylDivisibility.weyl O N N le_rfl (antiOf ν) := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact Submodule.subset_span ⟨w, by
        beta_reduce
        rw [← Formalism.GradedWeylDivisibility.lclosedeq_hw_map (Int.castRingHom O), Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_zsmul]; exact zsmul_mem hx c
  have h2 := GlobalTheory.WeylRowAll.rowAct_mem_weyl_square O N (antiOf ν) (antiOf_antitone ν) M _ h1
  have e : (fun y => ev f (g * y)) =
      fun y => eval (fun k : Fin N × Fin N => y k.1 k.2) (map O.subtype (Formalism.GradedWeylDivisibility.rowAct O M (map (Int.castRingHom O) f))) := by
    funext y
    unfold ev
    have : (eval (fun k : Fin N × Fin N => (g * y) k.1 k.2)).comp (map (Int.castRingHom ℂ_[p])) =
        ((eval (fun k : Fin N × Fin N => y k.1 k.2)).comp (map O.subtype)).comp
          ((Formalism.GradedWeylDivisibility.rowAct O M (n := N)).toRingHom.comp (map (Int.castRingHom O))) := by
      refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun v => ?_
      simp [Formalism.GradedWeylDivisibility.rowAct, Matrix.mul_apply, M, O]
    exact RingHom.congr_fun this f
  rw [e]
  generalize Formalism.GradedWeylDivisibility.rowAct O M (map (Int.castRingHom O) f) = F at h2
  induction h2 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨1, fun _ => 1, fun _ => Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ le_rfl (antiOf ν)), fun _ => by simp,
      fun _ => ?_, ?_⟩
    · rw [weyl_eq_antiOf]; exact Submodule.subset_span ⟨w, rfl⟩
    · funext y
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, ev]
      rw [← Formalism.GradedWeylDivisibility.lclosedeq_hw_map (Int.castRingHom O), Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map, map_map, hsub]
  | zero =>
    convert expands_zero (p := p) ν using 1
    funext z
    simp
  | add x y _ _ hx hy =>
    have := expands_add hx hy
    convert this using 1
    funext z
    simp
  | smul c x _ hx =>
    have := expands_smul (c : ℂ_[p]) c.2 hx
    convert this using 1
    funext z
    rw [smul_eq_C_mul, map_mul, map_C, eval_mul, eval_C]
    rfl
end GlobalTheory.WeylTensorSubst
