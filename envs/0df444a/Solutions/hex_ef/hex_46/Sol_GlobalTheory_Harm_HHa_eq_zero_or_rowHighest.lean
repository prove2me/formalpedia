-- Prove2me | solution 1 for GlobalTheory.Harm.HHa_eq_zero_or_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:30.964959+00:00
-- url     : https://prove2.me/submissions/f2246da7-821f-4f14-a3ec-d2b02219640b

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Harm_mem_HHa_iff_rename
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_Capelli_rowOp_lie
import Theorems.hex_11.hex_18.Thm_GlobalTheory_Harm_HighestUnique_rowOp_self
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_Harm_partOf_diffOf
import Theorems.hex_75.hex_61.Thm_GlobalTheory_Harm_sum_partOf
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_f5.hex_f5.Thm_GlobalTheory_highest_weight_antitone
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_rowAdd_invariant_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply


section
open MvPolynomial NumberField
namespace GlobalTheory.Harm
section Abstract
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]
private theorem X_mul_pderiv_mem_restrictTotalDegree {S' F' : Type*} [Field F'] [DecidableEq S'] {N : ℕ}
    (v u : S') {Q : MvPolynomial S' F'} (hQ : Q ∈ restrictTotalDegree S' F' N) :
    X v * pderiv u Q ∈ restrictTotalDegree S' F' N := by
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [pderiv_monomial]
  by_cases hu : m u = 0
  · simp [hu]
  · rw [mem_restrictTotalDegree] at hQ ⊢
    rw [X, monomial_mul, one_mul]
    have hle : Finsupp.single u 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hu)
    have hdeg : Finsupp.degree (Finsupp.single v 1 + (m - Finsupp.single u 1)) =
        Finsupp.degree m := by
      conv_rhs => rw [← add_tsub_cancel_of_le hle]
      simp only [map_add, Finsupp.degree_single]
    calc _ ≤ _ := totalDegree_monomial_le _ _
      _ = Finsupp.degree m := hdeg
      _ ≤ Q.totalDegree := le_totalDegree hm
      _ ≤ N := hQ
end Abstract
section Datum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
variable {n}
end Datum
end GlobalTheory.Harm
end

set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]
namespace GlobalTheory.Harm
theorem _root_.solution [CharZero K] [Fintype ι] [Fintype {τ // Ψ τ}] (a : ι → ℕ → ℕ) :
    (∀ P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K, P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a → P = 0) ∨
      ∃ (k : {τ // Ψ τ} → Fin p → ℕ) (k' : {τ // Ψ τ} → Fin q → ℕ),
        typeDegree k k' = ∑ τ, ∑ i : Fin (dim τ), a τ i ∧
        ∀ P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K, P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a ↔
          rename (typeLetterEquiv hσ hΨ hp hq n) P ∈ rowHighest K k k' := by
  classical
  by_cases hA : ∀ τ, Antitone fun i : Fin (dim τ) => a τ i
  · right
    have hx : ∀ t : {τ // Ψ τ}, partOf (diffOf fun x : Fin p => a t.1 x) = fun x : Fin p => a t.1 x :=
      fun t => partOf_diffOf fun x y hxy =>
        hA t.1 (show x.cast (hp _ t.2).symm ≤ y.cast (hp _ t.2).symm from hxy)
    have hy : ∀ t : {τ // Ψ τ},
        partOf (diffOf fun y : Fin q => a (σ t.1) y) = fun y : Fin q => a (σ t.1) y :=
      fun t => partOf_diffOf fun x y hxy =>
        hA (σ t.1) (show x.cast (hq _ t.2).symm ≤ y.cast (hq _ t.2).symm from hxy)
    refine ⟨fun t => diffOf fun x : Fin p => a t.1 x, fun t => diffOf fun y : Fin q => a (σ t.1) y,
      ?_, fun P => ?_⟩
    · have hg : ∀ τ (m : ℕ) (hm : dim τ = m), ∑ x : Fin m, a τ x = ∑ i : Fin (dim τ), a τ i := by
        intro τ m hm
        subst hm
        rfl
      simp only [typeDegree, ← sum_partOf, hx, hy]
      rw [Finset.sum_congr rfl fun t _ => by rw [hg t.1 p (hp _ t.2), hg (σ t.1) q (hq _ t.2)],
        Finset.sum_add_distrib, ← Fintype.sum_subtype_add_sum_subtype Ψ]
      congr 1
      · exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => rfl
      · refine Fintype.sum_equiv
          ⟨fun t => ⟨σ t.1, (hΨ (σ t.1)).2 ((hσ t.1).symm ▸ t.2)⟩, fun u => ⟨σ u.1, (hΨ u.1).1 u.2⟩,
            fun t => Subtype.ext (hσ t.1), fun u => Subtype.ext (hσ u.1)⟩ _ _ fun t => rfl
    · rw [mem_HHa_iff_rename hσ hΨ hp hq a P, mem_rowHighest_iff_rowAdd]
      simp only [hx, hy]
  · left
    intro P hP
    by_contra hP0
    apply hA
    intro τ
    have : Fintype (Formalism.L2.Pj.Letter ι dim n) :=
      inferInstanceAs (Fintype (Σ τ : ι, Fin (dim τ) × Fin n))
    simp only [Formalism.L2.Pj.HHa, Set.mem_setOf_eq, Formalism.L2.Pj.RowInv, Formalism.L2.Pj.RowDeg] at hP
    obtain ⟨-, hinv, hdeg⟩ := hP
    have hz : Function.Injective
        (fun x : Fin (dim τ) × Fin n => (⟨τ, x⟩ : Formalism.L2.Pj.Letter ι dim n)) :=
      fun x y h => eq_of_heq (Sigma.mk.inj h).2
    have hv : ∀ i j : Fin (dim τ), i < j →
        Capelli.rowOp K (fun x : Fin (dim τ) × Fin n => (⟨τ, x⟩ : Formalism.L2.Pj.Letter ι dim n)) i j P = 0 := by
      intro i j hij
      have hfun : ∀ t : K, (fun s => X s + ∑ k : Fin n,
          if s = (⟨τ, (j, k)⟩ : Formalism.L2.Pj.Letter ι dim n) then
            C t * X (⟨τ, (i, k)⟩ : Formalism.L2.Pj.Letter ι dim n) else 0) =
          (fun ℓ : Formalism.L2.Pj.Letter ι dim n =>
            if ∃ b, ℓ = ⟨τ, (j, b)⟩ then X ℓ + C t * X ⟨τ, (i, ℓ.2.2)⟩ else X ℓ) := by
        intro t
        funext ℓ
        split_ifs with hl
        · obtain ⟨b, rfl⟩ := hl
          rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hk
            rw [if_neg]
            intro h
            exact hk (congrArg (fun x : Formalism.L2.Pj.Letter ι dim n => x.2.2) h).symm
          · simp
        · rw [Finset.sum_eq_zero, add_zero]
          intro k _
          rw [if_neg]
          intro h
          exact hl ⟨k, h⟩
      have hall : ∀ t : K, bind₁ (fun s => X s + ∑ k : Fin n,
          if s = (⟨τ, (j, k)⟩ : Formalism.L2.Pj.Letter ι dim n) then
            C t * X (⟨τ, (i, k)⟩ : Formalism.L2.Pj.Letter ι dim n) else 0) P = P := by
        intro t
        rw [hfun t]
        exact hinv τ j i hij t
      have hw : Function.Injective fun k : Fin n => (⟨τ, (j, k)⟩ : Formalism.L2.Pj.Letter ι dim n) :=
        fun k k' h => congrArg (fun x : Formalism.L2.Pj.Letter ι dim n => x.2.2) h
      have huw : ∀ k l : Fin n, (⟨τ, (i, k)⟩ : Formalism.L2.Pj.Letter ι dim n) ≠ ⟨τ, (j, l)⟩ :=
        fun k l h => hij.ne (Fin.ext (congrArg (fun x : Formalism.L2.Pj.Letter ι dim n => (x.2.1 : ℕ)) h))
      rw [Capelli.rowOp_apply]
      exact ((rowAdd_invariant_iff (fun k : Fin n => (⟨τ, (i, k)⟩ : Formalism.L2.Pj.Letter ι dim n))
        (fun k : Fin n => (⟨τ, (j, k)⟩ : Formalism.L2.Pj.Letter ι dim n)) hw huw P).out 1 2).1 hall
    have hκ : ∀ i : Fin (dim τ),
        Capelli.rowOp K (fun x : Fin (dim τ) × Fin n => (⟨τ, x⟩ : Formalism.L2.Pj.Letter ι dim n)) i i P =
          (((a τ i : ℕ) : ℤ) : K) • P :=
      fun i => HighestUnique.rowOp_self _ fun m hm => hdeg m hm τ i
    have hW : ∀ i j : Fin (dim τ), ∀ w ∈ restrictTotalDegree (Formalism.L2.Pj.Letter ι dim n) K P.totalDegree,
        Capelli.rowOp K (fun x : Fin (dim τ) × Fin n => (⟨τ, x⟩ : Formalism.L2.Pj.Letter ι dim n)) i j w ∈
          restrictTotalDegree (Formalism.L2.Pj.Letter ι dim n) K P.totalDegree := by
      intro i j w hw
      rw [Capelli.rowOp_apply]
      exact Submodule.sum_mem _ fun k _ => X_mul_pderiv_mem_restrictTotalDegree _ _ hw
    have hant := highest_weight_antitone (K := K) _ (Capelli.rowOp_lie _ hz)
      (restrictTotalDegree (Formalism.L2.Pj.Letter ι dim n) K P.totalDegree) hW P
      (by simp [mem_restrictTotalDegree]) hP0 (fun i => ((a τ i : ℕ) : ℤ)) hv hκ
    intro x y hxy
    have h5 := hant hxy
    dsimp only at h5 ⊢
    exact_mod_cast h5
end GlobalTheory.Harm
