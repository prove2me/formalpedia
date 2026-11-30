-- Prove2me | solution 1 for GlobalTheory.ThLift.cls_eq_of_mem_Gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:27:22.84451+00:00
-- url     : https://prove2.me/submissions/0b973aab-fbd5-4441-b725-6038a9e56d88

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_47.hex_62.Thm_GlobalTheory_ThLift_toGQ_coe_eq
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_24.hex_61.Thm_GlobalTheory_KZ_ClsMod_smul_mem_of_toZModPow
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_KZ_H3_cls_props
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l w n : ℕ) [Fact l.Prime]
    (b : X.Fn l), b ∈ X.B N l w → ∀ (f : X.Kˣ), AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n f →
    ∀ γ ∈ Gam N l, ∀ s : ℤ, ((en γ 0 0 : ℤ) : ZMod (l ^ n)) = s → ((en γ 1 0 : ℤ) : ZMod (l ^ n)) = 0 →
    ∀ g : X.Kˣ, X.cls l n g = s ^ w • X.cls l n f →
    X.cls l n f = X.cls l n (Units.map (X.sl (ofSL γ)).toRingEquiv.toMonoidHom g) := by
  intro Ω _ _ ε X N l w n _ b hb f hf γ hγ s h0 h1 g hg
  have hsm : ∀ (r r' : ℤ_[l]) (y : X.Kl l ⧸ ((idl l) ^ n • (⊤ : Submodule ℤ_[l] (X.Kl l)))),
      PadicInt.toZModPow n r = PadicInt.toZModPow n r' → r • y = r' • y := by
    intro r r' y h
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← sub_smul]
    exact GlobalTheory.KZ.ClsMod.smul_mem_of_toZModPow (by rw [map_sub, h, sub_self]) v
  set u : Fin 2 → ℤ_[l] := Matrix.mulVec (mZl l (γ : Matrix (Fin 2) (Fin 2) ℤ)) ![1, 0] with hu
  have u0 : PadicInt.toZModPow n (u 0) = s := by
    rw [← h0, hu]; simp [mZl, Matrix.mulVec, dotProduct, en]
  have u1 : PadicInt.toZModPow n (u 1) = 0 := by
    rw [← h1, hu]; simp [mZl, Matrix.mulVec, dotProduct, en]
  have key : X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) b = b ∧
      AdicCompletion.eval (idl l) (X.Kl l) n (b u) =
        ((s : ℤ_[l]) ^ w) • AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) := by
    clear hf
    induction hb using Submodule.span_induction with
    | mem b hb =>
      refine ⟨hb.2 γ hγ, ?_⟩
      obtain ⟨c, -, hc⟩ := hb.1
      rw [hc, hc, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_smul]
      apply hsm
      simp only [map_mul, map_pow, u0, u1, map_intCast, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero,
        one_pow, one_mul]
      rcases Nat.eq_zero_or_pos (w - (i : ℕ)) with h | h
      · have : (i : ℕ) = w := by have := i.2; omega
        rw [this]
      · rw [zero_pow h.ne', mul_zero, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => exact ⟨by rw [map_add, hx.1, hy.1], by simp only [Pi.add_apply, map_add, hx.2, hy.2, smul_add]⟩
    | smul a x _ hx => exact ⟨by rw [map_smul, hx.1], by simp only [Pi.smul_apply, map_smul, hx.2, smul_comm a]⟩
  have e1 : X.kmap l (X.sl (ofSL γ)).toRingEquiv (b u) = b ![1, 0] := by
    have := congrFun key.1 ![1, 0]
    rw [← toGQ_coe_eq]
    exact this
  rw [← hf, ← e1]
  refine (GlobalTheory.KZ.H3.cls_props Ω ε X l n).2.2.2.2.2.1 _ _ _ ?_
  rw [key.2, hg, hf, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
end GlobalTheory.ThLift
