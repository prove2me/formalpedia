-- Prove2me | solution 1 for GlobalTheory.Shin.Mass.mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:46.84066+00:00
-- url     : https://prove2.me/submissions/cc5a69f5-68a7-4835-830a-34165303b287

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingHarishChandraInductionCharpolyFunction
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_Shin_Mass_gal_id
import Theorems.hex_65.hex_46.Thm_GlobalTheory_Shin_Mass_sum_comp_surj
import Theorems.hex_09.hex_9e.Thm_GlobalTheory_Shin_Mass_aux
import Theorems.hex_db.hex_b4.Thm_GlobalTheory_T_exists_blockParabolic_subgroup_levi_projection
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
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.Mass
namespace GlobalTheory.Shin.Mass
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (S : F[X] → ℂ), (Nat.card (GL (Fin a) F) : ℂ) * (Nat.card (GL (Fin b) F) : ℂ) * ∑ᶠ x, hc a b α β n x * star (chG S n x) = (Nat.card (GL (Fin n) F) : ℂ) * ∑ᶠ x : GL (Fin a) F, ∑ᶠ y : GL (Fin b) F, α x * β y * star (S (Matrix.charpoly (x : Matrix (Fin a) (Fin a) F) * Matrix.charpoly (y : Matrix (Fin b) (Fin b) F))) := by
  intro F _ _ a b n hn α β S
  obtain ⟨H, π, hH, hsurj, hπ, -, hchar⟩ := GlobalTheory.T.exists_blockParabolic_subgroup_levi_projection F a b n hn
  have hcl : IsCl (chG S n) := ((GlobalTheory.T.twistedHarishChandraInductionGL_isTwistedClassFunction F (RingHom.id F) a b n α β).2.2 S).2
  haveI : Fintype F := Fintype.ofFinite F
  set g : GL (Fin a) F × GL (Fin b) F → ℂ := fun z => α z.1 * β z.2 *
    star (S (Matrix.charpoly (z.1 : Matrix (Fin a) (Fin a) F) * Matrix.charpoly (z.2 : Matrix (Fin b) (Fin b) F)))
    with hg
  have hT : ∀ y : GL (Fin n) F, ∑ x : GL (Fin n) F, (if InPar a (y⁻¹ * x * y) then
      α (tlG a (y⁻¹ * x * y)) * β (brG a b (y⁻¹ * x * y)) else 0) * star (chG S n x) = ∑ p : H, g (π p) := by
    intro y
    rw [Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv _
      (fun p => (if InPar a p then α (tlG a p) * β (brG a b p) else 0) * star (chG S n p))
      (fun x => by simp [MulAut.conj_apply, show ∀ x y, chG S n (y⁻¹ * x * y) = chG S n x from hcl])]
    have h1 : ∀ p : GL (Fin n) F, (if InPar a p then α (tlG a p) * β (brG a b p) else 0) * star (chG S n p)
        = if p ∈ H then α (tlG a p) * β (brG a b p) * star (chG S n p) else 0 := by
      intro p; rw [hH p]; split_ifs <;> simp
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (p := (· ∈ H)) (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hg]
    rw [← hchar p, hπ p]
    rfl
  have hL : ∑ᶠ x, hc a b α β n x * star (chG S n x) = (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
      ∑ y : GL (Fin n) F, ∑ x : GL (Fin n) F, (if InPar a (y⁻¹ * x * y) then
      α (tlG a (y⁻¹ * x * y)) * β (brG a b (y⁻¹ * x * y)) else 0) * star (chG S n x) := by
    rw [finsum_eq_sum_of_fintype]
    simp only [hc, hcTw, gal_id, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  have hR : ∑ᶠ x : GL (Fin a) F, ∑ᶠ y : GL (Fin b) F, α x * β y * star (S (Matrix.charpoly (x : Matrix (Fin a) (Fin a) F) * Matrix.charpoly (y : Matrix (Fin b) (Fin b) F))) = ∑ z, g z := by
    simp only [finsum_eq_sum_of_fintype]
    rw [← Fintype.sum_prod_type']
  have hP : Nat.card {p : GL (Fin n) F // InPar a p} = Nat.card H :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hH x).symm))
  have hS := sum_comp_surj π hsurj g
  have hC := sum_comp_surj π hsurj (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod] at hC
  rw [hL, hR, hP]
  simp only [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hS]
  simp only [Nat.card_eq_fintype_card]
  have hne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hC] at hne ⊢
  push_cast at hne ⊢
  exact aux _ _ _ _ _ hne
end GlobalTheory.Shin.Mass
