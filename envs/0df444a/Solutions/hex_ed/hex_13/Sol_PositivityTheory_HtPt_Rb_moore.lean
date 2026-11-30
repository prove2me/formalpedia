-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.moore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:49:39.572183+00:00
-- url     : https://prove2.me/submissions/89561ea5-1be5-474f-8250-276cde9d3d4e

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Theorems.hex_cd.hex_9d.Thm_PositivityTheory_HtPt_Rb_mIdeal_isMaximal
import Theorems.hex_c0.hex_38.Thm_PositivityTheory_HtPt_Rb_finrank_eq
import Theorems.hex_d6.hex_a0.Thm_PositivityTheory_HtPt_Rb_frob_pow_inj
import Theorems.hex_0d.hex_76.Thm_PositivityTheory_HtPt_Rb_addHom_eq_zero
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_frob_pow_additive
import Theorems.hex_2b.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_apply
import Theorems.hex_13.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ σ : MulChar F R, (∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) → ∀ l : F → R, (∀ a b, l (a + b) - l a - l b ∈ Ideal.span {(p : R)}) → ∃ β : Fin f → R, (∀ a, l a - ∑ n, β n * (σ ^ p ^ (n : ℕ)) a ∈ Ideal.span {(p : R)}) ∧ ∀ β' : Fin f → R, (∀ a, l a - ∑ n, β' n * (σ ^ p ^ (n : ℕ)) a ∈ Ideal.span {(p : R)}) → ∀ n, β n - β' n ∈ Ideal.span {(p : R)} := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc σ hσ l hl
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let b : Module.Basis (Fin f) (ZMod p) F :=
    Module.finBasisOfFinrankEq (ZMod p) F (finrank_eq p F f hc)
  have hn : ∀ k : ℕ, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let M : Matrix (Fin f) (Fin f) R := Matrix.of fun n i => (σ ^ p ^ (n : ℕ)) (b i)
  have hadd := frob_pow_additive p F σ hσ
  have hdet : IsUnit M.det := by
    haveI := mIdeal_isMaximal v R hv
    haveI : IsDomain (R ⧸ mIdeal v R hv) := Ideal.Quotient.isDomain _
    by_contra hnu
    have hmem : M.det ∈ mIdeal v R hv := by
      rw [mem_mIdeal]
      exact lt_of_le_of_ne (hv.map_le_one _) fun h => hnu (hv.isUnit_of_one' h)
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det] at hmem
    obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hmem
    let φ : Fin f → (F →+* R ⧸ mIdeal v R hv) := fun n =>
      toHom v R hv hp F (σ ^ p ^ (n : ℕ)) (hadd n)
    have hinj : Function.Injective fun n => (φ n : F →* R ⧸ mIdeal v R hv) := by
      intro n m h
      refine frob_pow_inj p F f hc n m fun a => toHom_injective v R hv hp F σ hσ ?_
      have := DFunLike.congr_fun h a
      change Ideal.Quotient.mk _ ((σ ^ p ^ (n : ℕ)) a) =
        Ideal.Quotient.mk _ ((σ ^ p ^ (m : ℕ)) a) at this
      rw [MulChar.pow_apply' _ (hn _), MulChar.pow_apply' _ (hn _)] at this
      rw [toHom_apply, toHom_apply, map_pow σ, map_pow σ, this]
    have hli := (linearIndependent_monoidHom F (R ⧸ mIdeal v R hv)).comp _ hinj
    rw [Fintype.linearIndependent_iff] at hli
    apply hc0
    funext n
    refine hli c ?_ n
    funext a
    let ψ : F →+ R ⧸ mIdeal v R hv :=
      { toFun := fun a => ∑ n, c n * φ n a
        map_zero' := by simp
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] }
    have := addHom_eq_zero p b ψ (fun i => congrFun hcM i) a
    simpa [ψ, Finset.sum_apply] using this
  have hβ : ∀ β : Fin f → R,
      (∀ i, l (b i) - (β ᵥ* M) i ∈ Ideal.span {(p : R)}) →
      ∀ a, l a - ∑ n, β n * (σ ^ p ^ (n : ℕ)) a ∈ Ideal.span {(p : R)} := by
    intro β h a
    let ψ : F →+ R ⧸ Ideal.span {(p : R)} := AddMonoidHom.mk'
      (fun a => Ideal.Quotient.mk _ (l a - ∑ n, β n * (σ ^ p ^ (n : ℕ)) a)) (fun a b => by
        rw [← map_add, Ideal.Quotient.eq]
        have h2 : ∑ n, β n * ((σ ^ p ^ (n : ℕ)) (a + b) - (σ ^ p ^ (n : ℕ)) a -
            (σ ^ p ^ (n : ℕ)) b) ∈ Ideal.span {(p : R)} :=
          Ideal.sum_mem _ fun n _ => Ideal.mul_mem_left _ _ (hadd n a b)
        convert Ideal.sub_mem _ (hl a b) h2 using 1
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact addHom_eq_zero p b ψ (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)) a
  have hsol : ((fun i => l (b i)) ᵥ* M⁻¹) ᵥ* M = fun i => l (b i) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  refine ⟨(fun i => l (b i)) ᵥ* M⁻¹, hβ _ fun i => by rw [hsol]; simp, fun β' h' n => ?_⟩
  have e : (fun i => l (b i)) ᵥ* M⁻¹ - β' = ((fun i => l (b i)) - β' ᵥ* M) ᵥ* M⁻¹ := by
    rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  have e' := congrFun e n
  rw [Pi.sub_apply] at e'
  rw [e', Matrix.vecMul, dotProduct]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
  exact h' (b i)
end PositivityTheory.HtPt.Rb
