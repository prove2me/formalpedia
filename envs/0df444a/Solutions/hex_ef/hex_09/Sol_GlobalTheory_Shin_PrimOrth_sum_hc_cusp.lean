-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.sum_hc_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:09.061102+00:00
-- url     : https://prove2.me/submissions/69c51986-6f53-46be-acbe-819dd8b55730

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_a8.hex_73.Thm_GlobalTheory_Shin_PrimOrth_sum_inPar_psiG
import Theorems.hex_63.hex_c6.Thm_GlobalTheory_Shin_PrimOrth_psiG_zero
import Theorems.hex_66.hex_ce.Thm_GlobalTheory_Shin_PrimOrth_gal_id
import Theorems.hex_07.hex_e7.Thm_GlobalTheory_CuspGL_rootSum_isAdditive_and_pow_X_sub_one
import Theorems.hex_c4.hex_01.Thm_GlobalTheory_T_twistedHarishChandraInductionGL_isTwistedClassFunction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {F : Type} [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (S : F[X] → ℂ)
    (hS : S 1 = 0) (n k a : ℕ) (ha : a < n) :
    ∑ᶠ x : GL (Fin n) F, hc a (n - a) (psiG S a) (fun _ => 1) n x * star (cusp θ n k x) = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have h0 : ∀ x : GL (Fin n) F, hc 0 n (psiG S 0) (fun _ => 1) n x = 0 := by
      intro x; simp [hc, hcTw, psiG_zero, hS]
    simp only [Nat.sub_zero, h0, zero_mul, finsum_zero]
  haveI := Fintype.ofFinite (GL (Fin n) F)
  have hcl := (GlobalTheory.T.twistedHarishChandraInductionGL_isTwistedClassFunction F (RingHom.id F) 0 0 n (fun _ => 1) (fun _ => 1)).2.2 (rootSum θ k)
  have hR := (GlobalTheory.CuspGL.rootSum_isAdditive_and_pow_X_sub_one F θ k).1
  have key : ∀ y : GL (Fin n) F, ∑ x : GL (Fin n) F, (if InPar a (y⁻¹ * x * y) then
      psiG S a (tlG a (y⁻¹ * x * y)) * 1 else 0) * star (cusp θ n k x) = 0 := by
    intro y
    have e := Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv
      (fun x => (if InPar a (y⁻¹ * x * y) then psiG S a (tlG a (y⁻¹ * x * y)) * 1 else 0) * star (cusp θ n k x))
      (fun p => (if InPar a p then psiG S a (tlG a p) else 0) * star (cusp θ n k p)) (fun p => by
        have h2 : cusp θ n k (y⁻¹ * p * y) = cusp θ n k p := by
          unfold cusp; rw [hcl.1 p y]
        simp [MulAut.conj_apply, ← h2])
    rw [e]
    have L := sum_inPar_psiG (rootSum θ k) hR a n ha0 (by omega) (psiG S a)
    rw [finsum_eq_sum_of_fintype] at L
    simp only [cusp, star_mul']
    calc _ = star ((-1 : ℂ) ^ (n - 1)) * ∑ x : GL (Fin n) F, (if InPar a x then psiG S a (tlG a x) else 0) *
          star (psiG (rootSum θ k) n x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [L, mul_zero]
  rw [finsum_eq_sum_of_fintype]
  have hx : ∀ x : GL (Fin n) F, hc a (n - a) (psiG S a) (fun _ => 1) n x =
      (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ * ∑ y : GL (Fin n) F,
        (if InPar a (y⁻¹ * x * y) then psiG S a (tlG a (y⁻¹ * x * y)) * 1 else 0) := by
    intro x; simp only [hc, hcTw, gal_id, finsum_eq_sum_of_fintype]
  simp_rw [hx, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have := key y
  simp only [mul_one, mul_assoc] at this ⊢
  rw [this, mul_zero]
end GlobalTheory.Shin.PrimOrth
