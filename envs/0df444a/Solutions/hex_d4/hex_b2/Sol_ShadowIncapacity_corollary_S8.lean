-- Prove2me | solution 1 for ShadowIncapacity.corollary_S8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:05:50.966807+00:00
-- url     : https://prove2.me/submissions/fc46cb07-abb6-42ba-a598-b5a3f5649fc2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Theorems.hex_d1.hex_04.Thm_ShadowIncapacity_lemma_S7
import Theorems.hex_9c.hex_15.Thm_ShadowIncapacity_corollary_S1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace S8W

/-! ## Part G: Stinespring maps -/

section G

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma sMap_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (y y' : Y) :
    stinespringMap W M y y' = ∑ k, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y', k) a') := by
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]

lemma sComp_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (k k' : K) :
    stinespringComp W M k k' = ∑ y, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y, k') a') := by
  simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma sMap_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringMap W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sMap_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sComp_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringComp W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sComp_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sComp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sMap_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringMap W) := by
  intro M
  have h1 : (stinespringMap W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sComp_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringComp W) := by
  intro M
  have h1 : (stinespringComp W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sMap_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringMap W) := by
  intro r M hM
  let V : K → Matrix (Fin r × Y) (Fin r × X) ℂ := fun k =>
    Matrix.of fun p q => if p.1 = q.1 then W (p.2, k) q.2 else 0
  have h : ampR (stinespringMap W) M = ∑ k, V k * M * (V k)ᴴ := by
    ext ⟨s, y⟩ ⟨s', y'⟩
    simp only [ampR, Matrix.of_apply, sMap_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hM.mul_mul_conjTranspose_same (V k))

lemma sComp_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringComp W) := by
  intro r M hM
  let V : Y → Matrix (Fin r × K) (Fin r × X) ℂ := fun y =>
    Matrix.of fun p q => if p.1 = q.1 then W (y, p.2) q.2 else 0
  have h : ampR (stinespringComp W) M = ∑ y, V y * M * (V y)ᴴ := by
    ext ⟨s, k⟩ ⟨s', k'⟩
    simp only [ampR, Matrix.of_apply, sComp_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun y _ => hM.mul_mul_conjTranspose_same (V y))

lemma sMap_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsChannel (stinespringMap W) :=
  ⟨sMap_linear W, sMap_cp W, sMap_tp W hW⟩

lemma sComp_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) :
    IsChannel (stinespringComp W) :=
  ⟨sComp_linear W, sComp_cp W, sComp_tp W hW⟩

end G

/-! ## Part K: an isometry onto the range of a Hermitian matrix -/

section K

variable {B : Type} [Fintype B] [DecidableEq B]

lemma exists_iso_range (P : Matrix B B ℂ) (hP : P.IsHermitian) :
    ∃ (k : ℕ) (U : Matrix B (Fin k) ℂ), Uᴴ * U = 1 ∧
      LinearMap.range U.mulVecLin = LinearMap.range P.mulVecLin := by
  classical
  set Q : Matrix B B ℂ := (hP.eigenvectorUnitary : Matrix B B ℂ) with hQ
  set ev := hP.eigenvalues with hev
  let S : Finset B := Finset.univ.filter (fun i => ev i ≠ 0)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let U : Matrix B (Fin S.card) ℂ := Matrix.of fun b j => Q b (e j).1
  have hQQ : star Q * Q = 1 := Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.2
  have hspec : P = Q * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * star Q := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨S.card, U, ?_, ?_⟩
  · ext j j'
    have h1 := congrFun (congrFun hQQ (e j).1) (e j').1
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply]
    simp only [Matrix.star_apply] at h1
    rw [h1, Matrix.one_apply, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj; simp
    · have : (e j).1 ≠ (e j').1 := fun h => hjj (e.injective (Subtype.ext h))
      simp [hjj, this]
  · -- sums over `Fin S.card` versus sums over `S`
    have hsumS : ∀ f : B → ℂ, ∑ j, f (e j).1 = ∑ i, if ev i ≠ 0 then f i else 0 := by
      intro f
      rw [Equiv.sum_comp e (fun i : S => f i.1), Finset.sum_coe_sort S f, Finset.sum_filter]
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      let z : B → ℂ := fun i => if h : i ∈ S then w (e.symm ⟨i, h⟩) else 0
      let z' : B → ℂ := fun i => z i / ((ev i : ℝ) : ℂ)
      refine ⟨Q *ᵥ z', ?_⟩
      change P *ᵥ (Q *ᵥ z') = U *ᵥ w
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQQ, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      have h2 : ∀ i, ((ev i : ℝ) : ℂ) * z' i = if ev i ≠ 0 then z i else 0 := by
        intro i
        by_cases hi : ev i = 0
        · simp [hi]
        · have : ((ev i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
          simp only [z', ne_eq, hi, not_false_eq_true, if_true]
          field_simp
      have hzw : ∀ j, z (e j).1 = w j := by
        intro j
        simp [z]
      funext b
      simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp_rw [h2, mul_ite, mul_zero]
      rw [← hsumS (fun i => Q b i * z i)]
      simp_rw [hzw]
    · rintro y ⟨v, rfl⟩
      let z : B → ℂ := Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) *ᵥ (star Q *ᵥ v)
      refine ⟨fun j => z (e j).1, ?_⟩
      change U *ᵥ (fun j => z (e j).1) = P *ᵥ v
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      funext b
      change ∑ j, Q b (e j).1 * z (e j).1 = ∑ i, Q b i * z i
      rw [hsumS (fun i => Q b i * z i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : ev i = 0
      · have hz : z i = 0 := by
          show (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) *ᵥ (star Q *ᵥ v)) i = 0
          rw [Matrix.mulVec_diagonal, hi]
          simp
        simp [hi, hz]
      · simp [hi]

end K

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

lemma sMap_one_herm {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) : (stinespringMap V 1).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply, sMap_apply, sMap_apply, star_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  simp only [star_mul', star_star, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp; ring
  · simp [h, Ne.symm h]

lemma sComp_one_herm {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) : (stinespringComp V 1).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply, sComp_apply, sComp_apply, star_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  simp only [star_mul', star_star, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp; ring
  · simp [h, Ne.symm h]

end S8W

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Nonempty A]
    (V : Matrix (B × E) A ℂ) (hV : Vᴴ * V = 1)
    (hsh : CompleteShadowing (stinespringComp V) (stinespringMap V)) :
    CRE (stinespringComp V) (stinespringMap V) ∧
    (∀ n : ℕ, 1 ≤ n →
      P1 (tensorPow (stinespringMap V) n) = 0 ∧ Q1 (tensorPow (stinespringMap V) n) = 0) ∧
    Pcap (stinespringMap V) = 0 ∧ Qcap (stinespringMap V) = 0 := by
  have hN := S8W.sMap_channel V hV
  have hNc := S8W.sComp_channel V hV
  obtain ⟨kB, UB, hUB, hUBr⟩ := S8W.exists_iso_range (stinespringMap V 1) (S8W.sMap_one_herm V)
  obtain ⟨kE, UE, hUE, hUEr⟩ := S8W.exists_iso_range (stinespringComp V 1) (S8W.sComp_one_herm V)
  have h7 := lemma_S7 (stinespringMap V) (stinespringComp V) hN hNc hsh UB UE hUB hUE hUBr hUEr
  have hcre : CRE (stinespringComp V) (stinespringMap V) := h7.2.2.2.2.2
  exact ⟨hcre, corollary_S1 V hV hcre⟩
