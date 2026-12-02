-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.complex_doubleCech_swap_comm
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:05:11.198304+00:00
-- url     : https://prove2.me/submissions/def6f436-dd62-4713-a9ca-562ce522fcc7

import Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section DoubleCechSwapProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

private lemma neg_one_pow_swap_V (p b' a'' : ℕ) :
    (-1 : ℤ) ^ (b' * (a'' + 1)) * (-1 : ℤ) ^ (p + b') = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (b' * a'') := by
  rw [← pow_add, ← pow_add]
  have h1 : b' * (a'' + 1) + (p + b') = (p + b' * a'') + 2 * b' := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_swap_U (p b'' a' : ℕ) :
    (-1 : ℤ) ^ ((b'' + 1) * a') * (-1 : ℤ) ^ p =
      (-1 : ℤ) ^ (p + a') * (-1 : ℤ) ^ (b'' * a') := by
  rw [← pow_add, ← pow_add]
  congr 1; ring

private def swapTDR (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | 0, _, _, _, _, _ => 0
  | p' + 1, a', b', htot, β, α => (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
        (deRhamDiff K _ p' (x (p' + b') a' ⟨by omega⟩ p' b' ⟨rfl⟩ α β))

private def swapTV (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | _, 0, _, _, _, _ => 0
  | p, a'' + 1, b', htot, β, α => (-1 : ℤ) ^ p • (-1 : ℤ) ^ (b' * a'') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (x (p + b') a'' ⟨by omega⟩ p b' ⟨rfl⟩ α (β ∘ j.succAbove)))

private def swapTU (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | _, _, 0, _, _, _ => 0
  | p, a', b'' + 1, htot, β, α => (-1 : ℤ) ^ (p + a') • (-1 : ℤ) ^ (b'' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
            (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β))

private def swapSDR (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (α : Fin (b' + 1) → Fin U.m) → (β : Fin (a' + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p
  | 0, _, _, _, _, _ => 0
  | p' + 1, a', b', htot, α, β => deRhamDiff K _ p' (x (p' + b') a' ⟨by omega⟩ p' b' ⟨rfl⟩ α β)

private def swapSU (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (α : Fin (b' + 1) → Fin U.m) → (β : Fin (a' + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p
  | _, _, 0, _, _, _ => 0
  | p, a', b'' + 1, htot, α, β => (-1 : ℤ) ^ p •
      ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
          (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β)

private lemma doubleCechSwap_comm_lhs_dH (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (r' b' p a' r0 : ℕ) (hrb'd : r' + b' = m + 1) (hpa'd : p + a' = r')
    (htot : p + a' + b' = m + 1) (hr0 : r0 + 1 = r')
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (doubleCechBicomplex sX V U).dH r0 b'
      (doubleCechSwapLin sX U V m x r0 b' ⟨by omega⟩) p a' ⟨by omega⟩ β α =
    swapTDR sX U V m x p a' b' htot β α + swapTV sX U V m x p a' b' htot β α := by
  cases p with
  | zero =>
    cases a' with
    | zero => omega
    | succ a'' =>
      dsimp only [swapTDR, swapTV]
      conv_rhs => rw [zero_add, pow_zero, one_zsmul]
      change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
            ((-1 : ℤ) ^ (b' * a'') •
              deRhamSecRes sX
                (le_of_eq (inf_comm (a := V.inter (β ∘ j.succAbove)) (b := U.inter α))) 0
                (x (0 + b') a'' ⟨by omega⟩ 0 b' ⟨rfl⟩ α (β ∘ j.succAbove))) =
        (-1 : ℤ) ^ (b' * a'') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) 0
            (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0
                (x (0 + b') a'' ⟨by omega⟩ 0 b' ⟨rfl⟩ α (β ∘ j.succAbove)))
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, smul_comm]
  | succ p' =>
    cases a' with
    | zero =>
      dsimp only [swapTDR, swapTV]
      conv_rhs => rw [add_zero]
      change deRhamDiff K _ p' ((-1 : ℤ) ^ (b' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p'
            (x (p' + b') 0 ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) =
        (-1 : ℤ) ^ (b' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
            (deRhamDiff K _ p' (x (p' + b') 0 ⟨by omega⟩ p' b' ⟨rfl⟩ α β))
      rw [map_zsmul, deRhamMap_diff]
    | succ a'' =>
      dsimp only [swapTDR, swapTV]
      change deRhamDiff K _ p' ((-1 : ℤ) ^ (b' * (a'' + 1)) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p'
            (x (p' + b') (a'' + 1) ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) +
          (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
              (p' + 1)
              ((-1 : ℤ) ^ (b' * a'') •
                deRhamSecRes sX
                  (le_of_eq (inf_comm (a := V.inter (β ∘ j.succAbove)) (b := U.inter α)))
                  (p' + 1)
                  (x (p' + 1 + b') a'' ⟨by omega⟩ (p' + 1) b' ⟨rfl⟩ α (β ∘ j.succAbove))) =
        (-1 : ℤ) ^ (b' * (a'' + 1)) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
            (deRhamDiff K _ p' (x (p' + b') (a'' + 1) ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) +
        (-1 : ℤ) ^ (p' + 1) • (-1 : ℤ) ^ (b' * a'') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
            (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j))
                (p' + 1) (x (p' + 1 + b') a'' ⟨by omega⟩ (p' + 1) b' ⟨rfl⟩ α (β ∘ j.succAbove)))
      congr 1
      · rw [map_zsmul, deRhamMap_diff]
      · rw [map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
              smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ (b' * a''))]

/-- Helper decomposing the LHS of `doubleCechSwap.comm` into `(d_dR, δ_V, δ_U)`. -/
private lemma doubleCechSwap_comm_lhs (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (r' b' : ℕ) (hrb' : PLift (r' + b' = m + 1)) (p a' : ℕ) (hpa' : PLift (p + a' = r'))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (doubleCechBicomplex sX V U).totD m (doubleCechSwapLin sX U V m x) r' b' hrb' p a' hpa' β α =
      swapTDR sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTV sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTU sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α := by
  have hrb'd : r' + b' = m + 1 := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  have htot : p + a' + b' = m + 1 := by omega
  cases r' with
  | zero =>
    have hp0 : p = 0 := by omega
    have ha0 : a' = 0 := by omega
    subst hp0; subst ha0
    cases b' with
    | zero => omega
    | succ b'' =>
      rw [KBicomplex.totD_zero_succ]
      dsimp only [swapTDR, swapTV, swapTU]
      conv_rhs => simp only [zero_add, pow_zero, one_zsmul]
      change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) 0
            ((-1 : ℤ) ^ (b'' * 0) •
              deRhamSecRes sX
                (le_of_eq (inf_comm (a := V.inter β) (b := U.inter (α ∘ i.succAbove)))) 0
                (x (0 + b'') 0 ⟨by omega⟩ 0 b'' ⟨rfl⟩ (α ∘ i.succAbove) β)) =
        (-1 : ℤ) ^ (b'' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) 0
            (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (x (0 + b'') 0 ⟨by omega⟩ 0 b'' ⟨rfl⟩ (α ∘ i.succAbove) β))
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, smul_comm]
  | succ r0 =>
    cases b' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      dsimp only [swapTU]
      conv_rhs => rw [add_zero]
      exact doubleCechSwap_comm_lhs_dH sX U V m x (r0 + 1) 0 p a' r0 hrb'd hpa'd htot rfl β α
    | succ b'' =>
      rw [KBicomplex.totD_succ_succ]
      change (doubleCechBicomplex sX V U).dH r0 (b'' + 1)
          (doubleCechSwapLin sX U V m x r0 (b'' + 1) ⟨by omega⟩) p a' hpa' β α +
        (-1 : ℤ) ^ (r0 + 1) • (doubleCechBicomplex sX V U).dV (r0 + 1) b''
          (doubleCechSwapLin sX U V m x (r0 + 1) b'' ⟨by omega⟩) p a' hpa' β α =
        (swapTDR sX U V m x p a' (b'' + 1) htot β α + swapTV sX U V m x p a' (b'' + 1) htot β α) +
          swapTU sX U V m x p a' (b'' + 1) htot β α
      rw [doubleCechSwap_comm_lhs_dH sX U V m x (r0 + 1) (b'' + 1) p a' r0 hrb'd hpa'd htot rfl β α]
      congr 1
      have hr0eq : r0 + 1 = p + a' := hpa'd.symm
      dsimp only [swapTU]
      change (-1 : ℤ) ^ (r0 + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
            ((-1 : ℤ) ^ (b'' * a') •
              deRhamSecRes sX
                (le_of_eq (inf_comm (a := V.inter β) (b := U.inter (α ∘ i.succAbove)))) p
                (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β)) =
        (-1 : ℤ) ^ (p + a') • (-1 : ℤ) ^ (b'' * a') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
                (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β))
      rw [hr0eq, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
            smul_comm ((-1 : ℤ) ^ i.1) ((-1 : ℤ) ^ (b'' * a'))]

private lemma doubleCechSwap_comm_rhs_dH (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (p a' b' r0 : ℕ) (htot : p + a' + b' = m + 1) (hr0 : r0 + 1 = p + b')
    (α : Fin (b' + 1) → Fin U.m) (β : Fin (a' + 1) → Fin V.m) :
    (doubleCechBicomplex sX U V).dH r0 a' (x r0 a' ⟨by omega⟩) p b' ⟨hr0.symm⟩ α β =
    swapSDR sX U V m x p a' b' htot α β + swapSU sX U V m x p a' b' htot α β := by
  have htr_x : ∀ {r₁ r₂ a₁ p₁ b₁ : ℕ} (hr : r₁ = r₂)
      (h1 : r₁ + a₁ = m) (h2 : r₂ + a₁ = m) (hp1 : p₁ + b₁ = r₁) (hp2 : p₁ + b₁ = r₂)
      (α₁ : Fin (b₁ + 1) → Fin U.m) (β₁ : Fin (a₁ + 1) → Fin V.m),
      x r₁ a₁ ⟨h1⟩ p₁ b₁ ⟨hp1⟩ α₁ β₁ = x r₂ a₁ ⟨h2⟩ p₁ b₁ ⟨hp2⟩ α₁ β₁ := by
    intro r₁ r₂ a₁ p₁ b₁ hr _ _ _ _ _ _; subst hr; rfl
  cases p with
  | zero =>
    cases b' with
    | zero => omega
    | succ b'' =>
      dsimp only [swapSDR, swapSU]
      conv_rhs => rw [zero_add, pow_zero, one_zsmul]
      change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
            (x r0 a' ⟨by omega⟩ 0 b'' ⟨by omega⟩ (α ∘ i.succAbove) β) = _
      refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _
        (htr_x (by omega : r0 = 0 + b'') _ _ _ _ _ _))
  | succ p' =>
    cases b' with
    | zero =>
      dsimp only [swapSDR, swapSU]
      conv_rhs => rw [add_zero]
      change deRhamDiff K _ p' (x r0 a' ⟨by omega⟩ p' 0 ⟨by omega⟩ α β) = _
      exact congrArg _ (htr_x (by omega : r0 = p' + 0) _ _ _ _ _ _)
    | succ b'' =>
      dsimp only [swapSDR, swapSU]
      change deRhamDiff K _ p' (x r0 a' ⟨by omega⟩ p' (b'' + 1) ⟨by omega⟩ α β) +
          (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
              (p' + 1) (x r0 a' ⟨by omega⟩ (p' + 1) b'' ⟨by omega⟩ (α ∘ i.succAbove) β) = _
      congr 1
      · exact congrArg _ (htr_x (by omega : r0 = p' + (b'' + 1)) _ _ _ _ _ _)
      · congr 1
        refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _
          (htr_x (by omega : r0 = (p' + 1) + b'') _ _ _ _ _ _))

/-- Helper decomposing the RHS of `doubleCechSwap.comm` into `(d_dR, δ_V, δ_U)`. -/
private lemma doubleCechSwap_comm_rhs (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (r' b' : ℕ) (hrb' : PLift (r' + b' = m + 1)) (p a' : ℕ) (hpa' : PLift (p + a' = r'))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    doubleCechSwapLin sX U V (m + 1) ((doubleCechBicomplex sX U V).totD m x) r' b' hrb' p a' hpa' β α =
      swapTDR sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTV sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTU sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α := by
  have hrb'd : r' + b' = m + 1 := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  have htot : p + a' + b' = m + 1 := by omega
  have htr_x : ∀ {r₁ r₂ a₁ p₁ b₁ : ℕ} (hr : r₁ = r₂)
      (h1 : r₁ + a₁ = m) (h2 : r₂ + a₁ = m) (hp1 : p₁ + b₁ = r₁) (hp2 : p₁ + b₁ = r₂)
      (α₁ : Fin (b₁ + 1) → Fin U.m) (β₁ : Fin (a₁ + 1) → Fin V.m),
      x r₁ a₁ ⟨h1⟩ p₁ b₁ ⟨hp1⟩ α₁ β₁ = x r₂ a₁ ⟨h2⟩ p₁ b₁ ⟨hp2⟩ α₁ β₁ := by
    intro r₁ r₂ a₁ p₁ b₁ hr _ _ _ _ _ _; subst hr; rfl
  change (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        ((doubleCechBicomplex sX U V).totD m x (p + b') a' ⟨by omega⟩ p b' ⟨rfl⟩ α β) = _
  rcases Nat.eq_zero_or_pos (p + b') with hpb0 | hpbpos
  · have hp0 : p = 0 := by omega
    have hb0 : b' = 0 := by omega
    subst hp0; subst hb0
    cases a' with
    | zero => omega
    | succ a'' =>
      rw [KBicomplex.totD_zero_succ]
      dsimp only [swapTDR, swapTV, swapTU]
      conv_rhs => simp only [zero_add, add_zero, zero_mul, pow_zero, one_zsmul]
      simp only [zero_mul, pow_zero, one_zsmul]
      rfl
  · obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p + b' ≠ 0)
    have hpb' : r0 + 1 = p + b' := hr0.symm
    have htr_totD : ∀ (r : ℕ) (hr : r = p + b') (hr1 : r + a' = m + 1) (hr2 : p + b' = r),
        (doubleCechBicomplex sX U V).totD m x r a' ⟨hr1⟩ p b' ⟨hr2⟩ α β =
        (doubleCechBicomplex sX U V).totD m x (p + b') a' ⟨by omega⟩ p b' ⟨rfl⟩ α β := by
      intro r hr _ _; subst hr; rfl
    rw [← htr_totD (r0 + 1) hpb' (by omega) hpb'.symm]
    cases a' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      have hh := doubleCechSwap_comm_rhs_dH sX U V m x p 0 b' r0 htot hpb' α β
      change (-1 : ℤ) ^ (b' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            ((doubleCechBicomplex sX U V).dH r0 0 (x r0 0 ⟨by omega⟩) p b' ⟨hpb'.symm⟩ α β) = _
      rw [hh, map_add, smul_add]
      dsimp only [swapTV]
      conv_rhs => rw [add_zero]
      congr 1
      · cases p with
        | zero => dsimp only [swapSDR, swapTDR]; rw [map_zero, smul_zero]
        | succ p' => rfl
      · cases b' with
        | zero => dsimp only [swapSU, swapTU]; rw [map_zero, smul_zero]
        | succ b'' =>
          dsimp only [swapSU, swapTU]
          simp only [mul_zero, add_zero, pow_zero, one_zsmul, map_zsmul]
    | succ a'' =>
      rw [KBicomplex.totD_succ_succ]
      have hh := doubleCechSwap_comm_rhs_dH sX U V m x p (a'' + 1) b' r0 htot hpb' α β
      change (-1 : ℤ) ^ (b' * (a'' + 1)) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            ((doubleCechBicomplex sX U V).dH r0 (a'' + 1) (x r0 (a'' + 1) ⟨by omega⟩) p b'
                ⟨hpb'.symm⟩ α β +
              (-1 : ℤ) ^ (r0 + 1) • (doubleCechBicomplex sX U V).dV (r0 + 1) a''
                (x (r0 + 1) a'' ⟨by omega⟩) p b' ⟨hpb'.symm⟩ α β) = _
      rw [hh, map_add, map_add, smul_add, smul_add, add_right_comm]
      congr 1
      · congr 1
        · cases p with
          | zero => dsimp only [swapSDR, swapTDR]; rw [map_zero, smul_zero]
          | succ p' => rfl
        · dsimp only [swapTV]
          change (-1 : ℤ) ^ (b' * (a'' + 1)) •
              deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
                ((-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                  deRhamSecRes sX
                    (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                    (x (r0 + 1) a'' ⟨by omega⟩ p b' ⟨hpb'.symm⟩ α (β ∘ j.succAbove))) = _
          have hsum_eq :
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                  (x (r0 + 1) a'' ⟨by omega⟩ p b' ⟨hpb'.symm⟩ α (β ∘ j.succAbove))) =
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                  (x (p + b') a'' ⟨by omega⟩ p b' ⟨rfl⟩ α (β ∘ j.succAbove))) :=
            Finset.sum_congr rfl fun j _ => congrArg _ (congrArg _
              (htr_x hpb' _ _ _ _ _ _))
          rw [hsum_eq, hpb', map_zsmul, smul_smul, smul_smul, neg_one_pow_swap_V]
      · cases b' with
        | zero => dsimp only [swapSU, swapTU]; rw [map_zero, smul_zero]
        | succ b'' =>
          dsimp only [swapSU, swapTU]
          rw [map_zsmul, smul_smul, smul_smul, neg_one_pow_swap_U]

theorem doubleCechSwap_comm_ofNat (U V : FinAffineCover X) (m : ℕ) :
    ((doubleCechBicomplex sX V U).totD m).comp (doubleCechSwapLin sX U V m) =
      (doubleCechSwapLin sX U V (m + 1)).comp ((doubleCechBicomplex sX U V).totD m) := by
  refine LinearMap.ext fun (x : (doubleCechBicomplex sX U V).totObj m) => ?_
  funext r' b' hrb' p a' hpa' β α
  exact (doubleCechSwap_comm_lhs sX U V m x r' b' hrb' p a' hpa' β α).trans
    (doubleCechSwap_comm_rhs sX U V m x r' b' hrb' p a' hpa' β α).symm

end DoubleCechSwapProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry

universe u

theorem solution {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : HodgeComputer.CechDeRham.FinAffineCover X) (m : ℕ) :
    ((HodgeComputer.CechDeRham.doubleCechBicomplex sX V U).totD m).comp
        (HodgeComputer.CechDeRham.doubleCechSwapLin sX U V m) =
      (HodgeComputer.CechDeRham.doubleCechSwapLin sX U V (m + 1)).comp
        ((HodgeComputer.CechDeRham.doubleCechBicomplex sX U V).totD m) :=
  HodgeComputer.CechDeRham.doubleCechSwap_comm_ofNat sX U V m
