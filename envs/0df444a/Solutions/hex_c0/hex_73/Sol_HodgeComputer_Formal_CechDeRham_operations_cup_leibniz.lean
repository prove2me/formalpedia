-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.operations_cup_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:12:13.399278+00:00
-- url     : https://prove2.me/submissions/060e71d9-10b9-4608-b469-fdba490be476

import Definitions.hex_3d.hex_92.Def_HodgeComputerFormal_CechDeRham_Operations1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section CupProductProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

private lemma deRhamWedge_zsmul_left {R : Type u} [CommRing R] [Algebra K R]
    (p₁ p₂ : ℕ) (n : ℤ) (a : deRhamModule K R p₁) (b : deRhamModule K R p₂) :
    deRhamWedge K R p₁ p₂ (n • a) b = n • deRhamWedge K R p₁ p₂ a b :=
  LinearMap.congr_fun (map_zsmul (deRhamWedge K R p₁ p₂) n a) b

private lemma deRhamWedge_zsmul_right {R : Type u} [CommRing R] [Algebra K R]
    (p₁ p₂ : ℕ) (n : ℤ) (a : deRhamModule K R p₁) (b : deRhamModule K R p₂) :
    deRhamWedge K R p₁ p₂ a (n • b) = n • deRhamWedge K R p₁ p₂ a b :=
  map_zsmul (deRhamWedge K R p₁ p₂ a) n b

private lemma deRhamSecRes_zsmul {V W : X.Opens} (h : W ≤ V) (p : ℕ) (n : ℤ)
    (a : deRhamSec sX V p) :
    deRhamSecRes sX h p (n • a) = n • deRhamSecRes sX h p a :=
  map_zsmul (deRhamSecRes sX h p) n a

private lemma zsmul_eq_mul_zsmul {M : Type*} [AddCommGroup M] {a b c : ℤ}
    {x y : M} (h : a = b * c) (hxy : x = y) :
    a • x = b • c • y := by
  subst hxy; rw [h, mul_zsmul]

private lemma zsmul_2_eq_of_eq {M : Type*} [AddCommGroup M] {a b c d : ℤ}
    {x y : M} (h : a * b = c * d) (hxy : x = y) :
    a • b • x = c • d • y := by
  subst hxy; rw [← mul_zsmul, ← mul_zsmul, h]

private lemma zsmul_3_eq_of_eq {M : Type*} [AddCommGroup M] {a b c d e f : ℤ}
    {x y : M} (h : a * (b * c) = d * (e * f)) (hxy : x = y) :
    a • b • c • x = d • e • f • y := by
  subst hxy; rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_assoc, mul_assoc, h]

private lemma fin_sum_split_aw {M : Type*} [AddCommGroup M] (q₁ q₂ : ℕ)
    (T : Fin ((q₁ + q₂ + 1) + 1) → M) :
    ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) +
      (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
  let e : Fin (q₁ + 1) ⊕ Fin (q₂ + 1) ≃ Fin ((q₁ + q₂ + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e (fun z => T (e z)) T (fun _ => rfl), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => congrArg T (Fin.ext (by simp [e]))
  · refine Finset.sum_congr rfl fun j _ => congrArg T (Fin.ext (by simp [e]))

private def awWedge_faceTerm (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) (k : Fin ((q₁ + q₂ + 1) + 1)) :
    deRhamSec sX (opensInter U.open_ α) (p₁ + p₂) :=
  (-1 : ℤ) ^ k.1 •
    deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
      (deRhamSecRes sX
        ((opensInter_le_face U.open_ α k).trans (opensInter_le_awFront U.open_ (α ∘ k.succAbove)))
        p₁ (x ((α ∘ k.succAbove) ∘ awFront q₁ q₂)))
      (deRhamSecRes sX
        ((opensInter_le_face U.open_ α k).trans (opensInter_le_awBack U.open_ (α ∘ k.succAbove)))
        p₂ (y ((α ∘ k.succAbove) ∘ awBack q₁ q₂)))

private def awWedge_midTerm (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    deRhamSec sX (opensInter U.open_ α) (p₁ + p₂) :=
  (-1 : ℤ) ^ (q₁ + 1) •
    deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
      (deRhamSecRes sX (le_iInf fun r : Fin (q₁ + 1) => opensInter_le U.open_ α ⟨r.1, by omega⟩)
        p₁ (x (fun r => α ⟨r.1, by omega⟩)))
      (deRhamSecRes sX
        (le_iInf fun r : Fin (q₂ + 1) => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩)
        p₂ (y (fun r => α ⟨q₁ + 1 + r.1, by omega⟩)))

private lemma awWedge_cechDiff_hR1 (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
      (deRhamSecRes sX
          ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
            (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
        (cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
      (deRhamSecRes sX
          ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
            (opensInter_le_awBack U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
        (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) =
    (∑ i : Fin (q₁ + 1), awWedge_faceTerm sX U p₁ q₁ p₂ q₂ x y α ⟨i.1, by omega⟩) +
      awWedge_midTerm sX U p₁ q₁ p₂ q₂ x y α := by
  change deRhamWedge K _ p₁ p₂
      (deRhamSecRes sX
        ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
          (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
        (∑ i : Fin (q₁ + 2), _)) _ = _
  rw [map_sum, LinearMap.map_sum₂, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left, deRhamSecRes_comp_apply]
    dsimp only [awWedge_faceTerm]
    have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ i.castSucc.succAbove =
        (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
      funext r
      dsimp only [Function.comp_apply, awFront, finCongr]
      by_cases hlt : r.castSucc < i.castSucc
      · have hlt' : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
            (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
          change r.1 < i.1; exact hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
        congr 1
      · have hge : i.castSucc ≤ r.castSucc := le_of_not_gt hlt
        have hge' : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
            (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
          change i.1 ≤ r.1; exact hge
        rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
        congr 1
    have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
        (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
      funext r
      dsimp only [Function.comp_apply, awBack, finCongr]
      have hge : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
          (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
        change i.1 ≤ q₁ + r.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      congr 1; apply Fin.ext; change q₁ + 1 + r.1 = (q₁ + r.1) + 1; omega
    exact congrArg ((-1 : ℤ) ^ i.1 • ·)
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
        (deRhamSecRes_cech_congr sX U.open_ x hf1 _ _)
        (deRhamSecRes_cech_congr sX U.open_ y hf2 _ _))
  · rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left, deRhamSecRes_comp_apply]
    dsimp only [awWedge_midTerm]
    have hval : (Fin.last (q₁ + 1)).1 = q₁ + 1 := rfl
    rw [hval]
    have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ (Fin.last (q₁ + 1)).succAbove =
        (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
      funext r
      simp [awFront, finCongr, Fin.succAbove_last]
    have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
        (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
      funext r
      simp [awBack, finCongr]
    have hle1 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
      fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨r.1, by omega⟩ hx
    have hle2 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
      fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩ hx
    exact congrArg ((-1 : ℤ) ^ (q₁ + 1) • ·)
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
        (deRhamSecRes_cech_congr sX U.open_ x hf1 _ hle1)
        (deRhamSecRes_cech_congr sX U.open_ y hf2 _ hle2))

private lemma awWedge_cechDiff_hR2 (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    (-1 : ℤ) ^ q₁ •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
          (x (α ∘ awFront q₁ (q₂ + 1))))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
          (cechDiff sX U.open_ p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) =
    (-awWedge_midTerm sX U p₁ q₁ p₂ q₂ x y α) +
      (∑ j : Fin (q₂ + 1), awWedge_faceTerm sX U p₁ q₁ p₂ q₂ x y α ⟨q₁ + 1 + j.1, by omega⟩) := by
  change (-1 : ℤ) ^ q₁ • deRhamWedge K _ p₁ p₂ _
      (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
        (∑ j : Fin (q₂ + 2), _)) = _
  rw [map_sum, map_sum, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
  congr 1
  · rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right, Fin.val_zero, pow_zero, one_zsmul,
        deRhamSecRes_comp_apply]
    dsimp only [awWedge_midTerm]
    have hsign : -((-1 : ℤ) ^ (q₁ + 1)) = (-1 : ℤ) ^ q₁ := by
      rw [pow_succ, mul_neg_one, neg_neg]
    rw [← neg_smul, hsign]
    have hf1 : α ∘ awFront q₁ (q₂ + 1) = (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
      funext r; rfl
    have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ (0 : Fin (q₂ + 2)).succAbove =
        (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
      funext r
      simp only [Function.comp_apply, awBack, Fin.succAbove_zero, Fin.val_succ]
      congr 1; apply Fin.ext; change q₁ + (r.1 + 1) = q₁ + 1 + r.1; omega
    have hle1 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
      fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨r.1, by omega⟩ hx
    have hle2 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
      fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩ hx
    exact congrArg ((-1 : ℤ) ^ q₁ • ·)
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
        (deRhamSecRes_cech_congr sX U.open_ x hf1 _ hle1)
        (deRhamSecRes_cech_congr sX U.open_ y hf2 _ hle2))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right, ← mul_zsmul, ← pow_add,
        deRhamSecRes_comp_apply]
    dsimp only [awWedge_faceTerm]
    have hsign : (-1 : ℤ) ^ (q₁ + j.succ.1) = (-1 : ℤ) ^ (q₁ + 1 + j.1) := by
      congr 1; simp [Fin.val_succ]; omega
    have hf1 : α ∘ awFront q₁ (q₂ + 1) =
        (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
      funext r
      dsimp only [Function.comp_apply, awFront]
      have hlt : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
          (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
        change r.1 < q₁ + 1 + j.1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      rfl
    have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ j.succ.succAbove =
        (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
      funext r
      dsimp only [Function.comp_apply, awBack]
      by_cases hlt : r.castSucc < j.succ
      · have hlt' : (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
            (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
          have hltv : r.1 < j.1 + 1 := hlt
          change q₁ + r.1 < q₁ + 1 + j.1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
        rfl
      · have hge : j.succ ≤ r.castSucc := le_of_not_gt hlt
        have hge' : (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
            (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
          have hgev : j.1 + 1 ≤ r.1 := hge
          change q₁ + 1 + j.1 ≤ q₁ + r.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
        congr 1
    exact congrArg₂ (· • ·) hsign
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
        (deRhamSecRes_cech_congr sX U.open_ x hf1 _ _)
        (deRhamSecRes_cech_congr sX U.open_ y hf2 _ _))

/-- Pure Alexander–Whitney simplicial product (without `(-1)^{q₁ * p₂}` sign) satisfies the
simplicial Leibniz rule `δ(x ⌣_AW y) = (δ x) ⌣_AW y + (-1)^{q₁} • x ⌣_AW (δ y)`. -/
private lemma awWedge_cechDiff (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
        (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) +
      (-1 : ℤ) ^ q₁ •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (cechDiff sX U.open_ p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) := by
  have hLHS : cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
      (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      ∑ k : Fin ((q₁ + q₂ + 1) + 1), awWedge_faceTerm sX U p₁ q₁ p₂ q₂ x y α k := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂)
          (deRhamWedge K _ p₁ p₂ _ _) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]; rfl
  rw [hLHS, fin_sum_split_aw q₁ q₂ (awWedge_faceTerm sX U p₁ q₁ p₂ q₂ x y α),
      awWedge_cechDiff_hR1, awWedge_cechDiff_hR2]
  have hadd : ∀ {G : Type u} [AddCommGroup G] (a b m : G), a + b = (a + m) + (-m + b) :=
    fun a b m => by abel
  exact hadd _ _ (awWedge_midTerm sX U p₁ q₁ p₂ q₂ x y α)

private lemma deRhamDiff_wedge_cast {A : Type u} [CommRing A] [Algebra K A]
    (p₁ p₂ : ℕ) (ω₁ : deRhamModule K A p₁) (ω₂ : deRhamModule K A p₂) :
    deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂) =
      castForm (K := K) (Nat.succ_add p₁ p₂)
        (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂) +
      (-1 : ℤ) ^ p₁ • deRhamWedge K A p₁ (p₂ + 1) ω₁ (deRhamDiff K A p₂ ω₂) := by
  apply Subtype.ext
  have hcast_coe : ∀ (a b : ℕ) (hab : a = b) (η : deRhamModule K A a),
      (castForm (K := K) hab η).1 = η.1 := by
    intro a b hab η; subst hab; rfl
  change (deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂)).1 =
    (castForm (K := K) (Nat.succ_add p₁ p₂)
      (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂)).1 +
    ((-1 : ℤ) ^ p₁ • deRhamWedge K A p₁ (p₂ + 1) ω₁ (deRhamDiff K A p₂ ω₂)).1
  rw [hcast_coe]
  exact deRhamDiff_wedge K A p₁ p₂ ω₁ ω₂

private lemma deRhamDiff_cechCupPiece_right (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q₁ + q₂ + 1) → Fin U.m) :
    (-1 : ℤ) ^ (q₁ * p₂ + p₁) •
      deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
        (deRhamWedge K (Sec sX (opensInter U.open_ (α ∘ finCongr rfl))) p₁ (p₂ + 1)
          (deRhamSecRes sX (opensInter_le_awFront U.open_ (α ∘ finCongr rfl)) p₁
            (x ((α ∘ finCongr rfl) ∘ awFront q₁ q₂)))
          (deRhamDiff K _ p₂
            (deRhamSecRes sX (opensInter_le_awBack U.open_ (α ∘ finCongr rfl)) p₂
              (y ((α ∘ finCongr rfl) ∘ awBack q₁ q₂))))) =
    (-1 : ℤ) ^ (p₁ + q₁) •
      cechCupPiece sX U (rfl : p₁ + (p₂ + 1) = (p₁ + p₂) + 1) rfl
        x (cechDeRhamDH sX U p₂ q₂ y) α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr rfl
  have hd2 : deRhamDiff K _ p₂
      (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))) =
      deRhamSecRes sX (opensInter_le_awBack U.open_ γ) (p₂ + 1)
        (cechDeRhamDH sX U p₂ q₂ y (γ ∘ awBack q₁ q₂)) :=
    (deRhamMap_diff (secRes sX (opensInter_le_awBack U.open_ γ)) p₂ (y (γ ∘ awBack q₁ q₂))).symm
  dsimp only [cechCupPiece, castForm]
  rw [LinearMap.id_apply]
  have hpow : (-1 : ℤ) ^ (q₁ * p₂ + p₁) = (-1 : ℤ) ^ (p₁ + q₁) * (-1 : ℤ) ^ (q₁ * (p₂ + 1)) := by
    rw [← pow_add]
    have h1 : p₁ + q₁ + q₁ * (p₂ + 1) = (q₁ * p₂ + p₁) + 2 * q₁ := by ring
    rw [h1, pow_add (-1 : ℤ) (q₁ * p₂ + p₁) (2 * q₁), pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow,
        mul_one]
  refine zsmul_eq_mul_zsmul hpow ?_
  refine congrArg (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + (p₂ + 1))) ?_
  refine congrArg (deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ (p₂ + 1) _) ?_
  exact hd2

private lemma deRhamDiff_cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    deRhamDiff K (Sec sX (U.inter α)) p (cechCupPiece sX U hp hq x y α) =
      cechCupPiece sX U (by omega : (p₁ + 1) + p₂ = p + 1) hq
        (cechDeRhamDH sX U p₁ q₁ x) y α +
      (-1 : ℤ) ^ (p₁ + q₁) •
        cechCupPiece sX U (by omega : p₁ + (p₂ + 1) = p + 1) hq
          x (cechDeRhamDH sX U p₂ q₂ y) α := by
  subst hp; subst hq
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr rfl
  let A := Sec sX (opensInter U.open_ γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  change deRhamDiff K (Sec sX (opensInter U.open_ α)) (p₁ + p₂)
      ((-1 : ℤ) ^ (q₁ * p₂) •
        deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)) = _
  rw [map_zsmul, ← deRhamMap_diff (secRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)))]
  change (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
        (deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂)) = _
  rw [deRhamDiff_wedge_cast, map_add, smul_add, map_zsmul, smul_smul, ← pow_add]
  congr 1
  · have hd1 : deRhamDiff K A p₁ ω₁ =
        deRhamSecRes sX (opensInter_le_awFront U.open_ γ) (p₁ + 1)
          (cechDeRhamDH sX U p₁ q₁ x (γ ∘ awFront q₁ q₂)) :=
      (deRhamMap_diff (secRes sX (opensInter_le_awFront U.open_ γ)) p₁ (x (γ ∘ awFront q₁ q₂))).symm
    have heq : deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
        (castForm (K := K) (Nat.succ_add p₁ p₂)
          (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂)) =
        castForm (K := K) (Nat.succ_add p₁ p₂)
          (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) ((p₁ + 1) + p₂)
            (deRhamWedge K A (p₁ + 1) p₂
              (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) (p₁ + 1)
                (cechDeRhamDH sX U p₁ q₁ x (γ ∘ awFront q₁ q₂))) ω₂)) := by
      rw [castForm_deRhamMap, hd1]
    rw [heq]
    rfl
  · exact deRhamDiff_cechCupPiece_right sX U p₁ q₁ p₂ q₂ x y α

private lemma cechDiff_cechCupPiece_left (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) =
    cechCupPiece sX U rfl (by omega : (q₁ + 1) + q₂ = (q₁ + q₂) + 1)
      ((-1 : ℤ) ^ p₁ • cechDiff sX U.open_ p₁ q₁ x) y α := by
  dsimp only [cechCupPiece, castForm]
  simp only [LinearMap.id_apply, deRhamMap_wedge, deRhamSecRes_comp_apply]
  change (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _ _ =
    (-1 : ℤ) ^ ((q₁ + 1) * p₂) •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX _ p₁
          ((-1 : ℤ) ^ p₁ • cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        _
  rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left]
  exact zsmul_2_eq_of_eq
    (by rw [← pow_add, ← pow_add]; congr 1; ring)
    (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b) rfl rfl)

private lemma cechDiff_cechCupPiece_right (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) • (-1 : ℤ) ^ q₁ •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
          (x (α ∘ awFront q₁ (q₂ + 1))))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
          (cechDiff sX U.open_ p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) =
    (-1 : ℤ) ^ (p₁ + q₁) •
      cechCupPiece sX U rfl (rfl : q₁ + (q₂ + 1) = (q₁ + q₂) + 1)
        x ((-1 : ℤ) ^ p₂ • cechDiff sX U.open_ p₂ q₂ y) α := by
  dsimp only [cechCupPiece, castForm]
  simp only [LinearMap.id_apply, deRhamMap_wedge, deRhamSecRes_comp_apply]
  change (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) • (-1 : ℤ) ^ q₁ •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _ _ =
    (-1 : ℤ) ^ (p₁ + q₁) • (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _
        (deRhamSecRes sX _ p₂
          ((-1 : ℤ) ^ p₂ • cechDiff sX U.open_ p₂ q₂ y ((α ∘ finCongr rfl) ∘ awBack q₁ (q₂ + 1))))
  rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right]
  exact zsmul_3_eq_of_eq
    (by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring)
    (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b) rfl rfl)

private lemma cechDiff_cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q + 1) + 1) → Fin U.m) :
    (-1 : ℤ) ^ p • cechDiff sX U.open_ p q (cechCupPiece sX U hp hq x y) α =
      cechCupPiece sX U hp (by omega : (q₁ + 1) + q₂ = q + 1)
        ((-1 : ℤ) ^ p₁ • cechDiff sX U.open_ p₁ q₁ x) y α +
      (-1 : ℤ) ^ (p₁ + q₁) •
        cechCupPiece sX U hp (by omega : q₁ + (q₂ + 1) = q + 1)
          x ((-1 : ℤ) ^ p₂ • cechDiff sX U.open_ p₂ q₂ y) α := by
  subst hp; subst hq
  have hpiece_eq : cechCupPiece sX U rfl rfl x y =
      fun γ => (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))) := by
    funext γ
    simp only [cechCupPiece, castForm, LinearMap.id_apply]
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    congr 1
  rw [hpiece_eq]
  have hpull : cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
      (fun γ => (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      (-1 : ℤ) ^ (q₁ * p₂) •
        cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
          (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂)
          ((-1 : ℤ) ^ (q₁ * p₂) • _) =
      (-1 : ℤ) ^ (q₁ * p₂) • ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂) _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_comm]
  rw [hpull, awWedge_cechDiff, smul_add, smul_add]
  exact congrArg₂ (· + ·) (cechDiff_cechCupPiece_left sX U p₁ q₁ p₂ q₂ x y α)
    (cechDiff_cechCupPiece_right sX U p₁ q₁ p₂ q₂ x y α)

private def totDH (U : FinAffineCover X) (m : ℕ) (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) :=
  fun p q h =>
    match p with
    | 0 => 0
    | p' + 1 => cechDeRhamDH sX U p' q (x p' q ⟨by have := h.down; omega⟩)

private def totDV (U : FinAffineCover X) (m : ℕ) (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) :=
  fun p q h =>
    match q with
    | 0 => 0
    | q' + 1 => (-1 : ℤ) ^ p • cechDiff sX U.open_ p q' (x p q' ⟨by have := h.down; omega⟩)

private lemma totD_eq_totDH_add_totDV (U : FinAffineCover X) (m : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totD m x = totDH sX U m x + totDV sX U m x := by
  funext p q h
  have hd : p + q = m + 1 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [KBicomplex.totD_zero_succ]
      change cechDiff sX U.open_ 0 q' (x 0 q' ⟨by omega⟩) =
        (0 : cechObj sX U.open_ 0 (q' + 1)) + (-1 : ℤ) ^ 0 • cechDiff sX U.open_ 0 q' (x 0 q' ⟨by omega⟩)
      conv_rhs => rw [zero_add, pow_zero, one_zsmul]
  | succ p' =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      change cechDeRhamDH sX U p' 0 (x p' 0 ⟨by omega⟩) =
        cechDeRhamDH sX U p' 0 (x p' 0 ⟨by omega⟩) + (0 : cechObj sX U.open_ (p' + 1) 0)
      conv_rhs => rw [add_zero]
    | succ q' =>
      rw [KBicomplex.totD_succ_succ]
      rfl

theorem cechCup_totD (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n) :
    (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n ((cechDeRhamBicomplex sX U).totD m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x ((cechDeRhamBicomplex sX U).totD n y) := by
  rw [totD_eq_totDH_add_totDV, totD_eq_totDH_add_totDV sX U m x, totD_eq_totDH_add_totDV sX U n y,
      map_add, LinearMap.add_apply, map_add, map_add, smul_add]
  have hH : totDH sX U (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n (totDH sX U m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x (totDH sX U n y) := by
    funext p q h α
    have hd : p + q = m + n + 1 := h.down
    cases p with
    | zero =>
      change (0 : deRhamSec sX (U.inter α) 0) =
        (∑ p₁ : Fin 1, _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin 1, _
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 : (if hq₁ : 0 ≤ m + 1 ∧ m + 1 - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m + 1 - 0) (p₂ := 0 - 0) (q₂ := q - (m + 1 - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (totDH sX U m x 0 (m + 1 - 0) ⟨by omega⟩) (y (0 - 0) (q - (m + 1 - 0)) ⟨by omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_left sX U _ _ _ α
        · rfl
      have h2 : (if hq₁ : 0 ≤ m ∧ m - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m - 0) (p₂ := 0 - 0) (q₂ := q - (m - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (x 0 (m - 0) ⟨by omega⟩) (totDH sX U n y (0 - 0) (q - (m - 0)) ⟨by omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_right sX U _ _ _ α
        · rfl
      dsimp only [Fin.val_zero]
      change (0 : deRhamSec sX (U.inter α) 0) =
        (if hq₁ : 0 ≤ m + 1 ∧ m + 1 - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m + 1 - 0) (p₂ := 0 - 0) (q₂ := q - (m + 1 - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (totDH sX U m x 0 (m + 1 - 0) ⟨by omega⟩) (y (0 - 0) (q - (m + 1 - 0)) ⟨by omega⟩) α
          else 0) +
        (-1 : ℤ) ^ m •
        (if hq₁ : 0 ≤ m ∧ m - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m - 0) (p₂ := 0 - 0) (q₂ := q - (m - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (x 0 (m - 0) ⟨by omega⟩) (totDH sX U n y (0 - 0) (q - (m - 0)) ⟨by omega⟩) α
          else 0)
      rw [h1, h2, smul_zero, add_zero]
    | succ p' =>
      change deRhamDiff K _ p' (∑ p₁ : Fin (p' + 1), _) =
        (∑ p₁ : Fin (p' + 2), _) + (-1 : ℤ) ^ m • (∑ p₁ : Fin (p' + 2), _)
      rw [map_sum]
      conv_rhs =>
        arg 1
        rw [Fin.sum_univ_succ]
      conv_rhs =>
        arg 2
        arg 2
        rw [Fin.sum_univ_castSucc]
      have hzero1 : (if hq₁ : (0 : Fin (p' + 2)).1 ≤ m + 1 ∧ m + 1 - (0 : Fin (p' + 2)).1 ≤ q then
          cechCupPiece sX U (p₁ := (0 : Fin (p' + 2)).1) (q₁ := m + 1 - (0 : Fin (p' + 2)).1)
            (p₂ := p' + 1 - (0 : Fin (p' + 2)).1) (q₂ := q - (m + 1 - (0 : Fin (p' + 2)).1))
            (p := p' + 1) (q := q)
            (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero] at hq₁ ⊢; omega)
            (totDH sX U m x (0 : Fin (p' + 2)).1 (m + 1 - (0 : Fin (p' + 2)).1) ⟨by simp⟩)
            (y (p' + 1 - (0 : Fin (p' + 2)).1) (q - (m + 1 - (0 : Fin (p' + 2)).1))
              ⟨by simp only [Fin.val_zero] at hq₁ ⊢; omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_left sX U _ _ _ α
        · rfl
      have hzero2 : (if hq₁ : (Fin.last (p' + 1)).1 ≤ m ∧ m - (Fin.last (p' + 1)).1 ≤ q then
          cechCupPiece sX U (p₁ := (Fin.last (p' + 1)).1) (q₁ := m - (Fin.last (p' + 1)).1)
            (p₂ := p' + 1 - (Fin.last (p' + 1)).1) (q₂ := q - (m - (Fin.last (p' + 1)).1))
            (p := p' + 1) (q := q)
            (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last] at hq₁ ⊢; omega)
            (x (Fin.last (p' + 1)).1 (m - (Fin.last (p' + 1)).1) ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩)
            (totDH sX U n y (p' + 1 - (Fin.last (p' + 1)).1) (q - (m - (Fin.last (p' + 1)).1))
              ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : (Fin.last (p' + 1)).1 + r = p' + 1),
              cechCupPiece sX U hp'
                (by simp only [Fin.val_last] at hq₁ ⊢; omega :
                  (m - (Fin.last (p' + 1)).1) + (q - (m - (Fin.last (p' + 1)).1)) = q)
                (x (Fin.last (p' + 1)).1 (m - (Fin.last (p' + 1)).1)
                  ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩)
                (totDH sX U n y r (q - (m - (Fin.last (p' + 1)).1))
                  ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
          exact hz (p' + 1 - (Fin.last (p' + 1)).1) (by simp only [Fin.val_last]; omega) _
        · rfl
      rw [hzero1, hzero2, zero_add, add_zero, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      have hiff1 : (p₁.succ.1 ≤ m + 1 ∧ m + 1 - p₁.succ.1 ≤ q) ↔ (p₁.1 ≤ m ∧ m - p₁.1 ≤ q) := by
        simp only [Fin.val_succ]; omega
      have hiff2 : (p₁.castSucc.1 ≤ m ∧ m - p₁.castSucc.1 ≤ q) ↔ (p₁.1 ≤ m ∧ m - p₁.1 ≤ q) := by
        simp only [Fin.val_castSucc]
      by_cases hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q
      · have hq₁' := hiff1.mpr hq₁
        have hq₁'' := hiff2.mpr hq₁
        rw [dif_pos hq₁, dif_pos hq₁', dif_pos hq₁'']
        let x1 : cechObj sX U.open_ p₁.1 (m - p₁.1) := x p₁.1 (m - p₁.1) ⟨by omega⟩
        let y1 : cechObj sX U.open_ (p' - p₁.1) (q - (m - p₁.1)) :=
          y (p' - p₁.1) (q - (m - p₁.1)) ⟨by omega⟩
        change deRhamDiff K (Sec sX (U.inter α)) p'
            (cechCupPiece sX U (by omega : p₁.1 + (p' - p₁.1) = p')
              (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q) x1 y1 α) = _
        rw [deRhamDiff_cechCupPiece sX U _ _ x1 y1 α]
        have hsign : (-1 : ℤ) ^ (p₁.1 + (m - p₁.1)) = (-1 : ℤ) ^ m := by
          congr 1; omega
        rw [hsign]
        congr 1
        · dsimp only [Fin.val_succ]
          have hsub : m + 1 - (p₁.1 + 1) = m - p₁.1 := by omega
          have hp2 : p' + 1 - (p₁.1 + 1) = p' - p₁.1 := by omega
          have hpiece1 : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ = m - p₁.1) (hk₂ : k₂ = p' - p₁.1)
              (hp' : (p₁.1 + 1) + k₂ = p' + 1) (hq' : k₁ + (q - k₁) = q),
              cechCupPiece sX U hp' hq'
                (totDH sX U m x (p₁.1 + 1) k₁ ⟨by omega⟩)
                (y k₂ (q - k₁) ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : (p₁.1 + 1) + (p' - p₁.1) = p' + 1)
                (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                (cechDeRhamDH sX U p₁.1 (m - p₁.1) x1) y1 α := by
            intro k₁ k₂ hk₁ hk₂ hp' hq'; subst hk₁; subst hk₂; rfl
          exact (hpiece1 (m + 1 - (p₁.1 + 1)) (p' + 1 - (p₁.1 + 1)) hsub hp2 _ _).symm
        · dsimp only [Fin.val_castSucc]
          have hp2 : p' + 1 - p₁.1 = (p' - p₁.1) + 1 := by omega
          have hpiece : ∀ (k : ℕ) (hk : k = p' - p₁.1 + 1) (hp' : p₁.1 + k = p' + 1),
              cechCupPiece sX U hp' (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                x1 (totDH sX U n y k (q - (m - p₁.1)) ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p' - p₁.1 + 1) = p' + 1)
                (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                x1 (cechDeRhamDH sX U (p' - p₁.1) (q - (m - p₁.1)) y1) α := by
            intro k hk hp'; subst hk; rfl
          exact congrArg ((-1 : ℤ) ^ m • ·) (hpiece (p' + 1 - p₁.1) hp2 _).symm
      · have hn1 := mt hiff1.mp hq₁
        have hn2 := mt hiff2.mp hq₁
        rw [dif_neg hq₁, dif_neg hn1, dif_neg hn2, map_zero, smul_zero, add_zero]
  have hV : totDV sX U (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n (totDV sX U m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x (totDV sX U n y) := by
    funext p q h α
    have hd : p + q = m + n + 1 := h.down
    cases q with
    | zero =>
      change (0 : deRhamSec sX (U.inter α) p) =
        (∑ p₁ : Fin (p + 1), _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin (p + 1), _
      have h1 : ∀ p₁ : Fin (p + 1),
          (if hq₁ : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ 0 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m + 1 - p₁.1) (p₂ := p - p₁.1)
              (q₂ := 0 - (m + 1 - p₁.1)) (p := p) (q := 0) (by omega) (by omega)
              (totDV sX U m x p₁.1 (m + 1 - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (0 - (m + 1 - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
        intro p₁
        split_ifs with hq₁
        · have hq0 : m + 1 - p₁.1 = 0 := by omega
          have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : r + (0 - r) = 0),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hp'
                (totDV sX U m x p₁.1 r ⟨by omega⟩) (y (p - p₁.1) (0 - r) ⟨by omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_left sX U _ _ _ α
          exact hz (m + 1 - p₁.1) hq0 _
        · rfl
      have h2 : ∀ p₁ : Fin (p + 1),
          (if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ 0 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
              (q₂ := 0 - (m - p₁.1)) (p := p) (q := 0) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (totDV sX U n y (p - p₁.1) (0 - (m - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
        intro p₁
        split_ifs with hq₁
        · have hq0 : 0 - (m - p₁.1) = 0 := by omega
          have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : (m - p₁.1) + r = 0),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hp'
                (x p₁.1 (m - p₁.1) ⟨by omega⟩) (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
          exact hz (0 - (m - p₁.1)) hq0 _
        · rfl
      rw [Finset.sum_eq_zero fun p₁ _ => h1 p₁, Finset.sum_eq_zero fun p₁ _ => h2 p₁,
          smul_zero, add_zero]
    | succ q' =>
      change (-1 : ℤ) ^ p • cechDiff sX U.open_ p q' (fun γ => ∑ p₁ : Fin (p + 1), _) α =
        (∑ p₁ : Fin (p + 1), _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin (p + 1), _
      have hdiff_sum : cechDiff sX U.open_ p q'
          (fun γ => ∑ p₁ : Fin (p + 1),
            if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' then
              cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
                (q₂ := q' - (m - p₁.1)) (by omega) (by omega)
                (x p₁.1 (m - p₁.1) ⟨by omega⟩) (y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩) γ
            else 0) α =
          ∑ p₁ : Fin (p + 1),
            if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' then
              cechDiff sX U.open_ p q'
                (cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
                  (q₂ := q' - (m - p₁.1)) (by omega) (by omega)
                  (x p₁.1 (m - p₁.1) ⟨by omega⟩) (y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩)) α
            else 0 := by
        change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face U.open_ α k) p (∑ p₁ : Fin (p + 1), _) = _
        simp_rw [map_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        split_ifs with hq₁
        · rfl
        · exact Finset.sum_eq_zero fun k _ => by rw [map_zero, smul_zero]
      rw [hdiff_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases h1 : p₁.1 ≤ m ∧ m - p₁.1 ≤ q'
      · have h2 : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ q' + 1 := by omega
        have h3 : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' + 1 := by omega
        rw [dif_pos h1, dif_pos h2, dif_pos h3]
        let x1 : cechObj sX U.open_ p₁.1 (m - p₁.1) := x p₁.1 (m - p₁.1) ⟨by omega⟩
        let y1 : cechObj sX U.open_ (p - p₁.1) (q' - (m - p₁.1)) :=
          y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩
        change (-1 : ℤ) ^ p • cechDiff sX U.open_ p q'
            (cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
              (by omega : (m - p₁.1) + (q' - (m - p₁.1)) = q') x1 y1) α = _
        rw [cechDiff_cechCupPiece sX U _ _ x1 y1 α]
        have hsign : (-1 : ℤ) ^ (p₁.1 + (m - p₁.1)) = (-1 : ℤ) ^ m := by
          congr 1; omega
        rw [hsign]
        congr 1
        · have hq1 : m + 1 - p₁.1 = (m - p₁.1) + 1 := by omega
          have hq2 : q' + 1 - (m + 1 - p₁.1) = q' - (m - p₁.1) := by omega
          have hz : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ = (m - p₁.1) + 1) (hr₂ : r₂ = q' - (m - p₁.1))
              (hq' : r₁ + r₂ = q' + 1),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                (totDV sX U m x p₁.1 r₁ ⟨by omega⟩) (y (p - p₁.1) r₂ ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
                (by omega : (m - p₁.1 + 1) + (q' - (m - p₁.1)) = q' + 1)
                ((-1 : ℤ) ^ p₁.1 • cechDiff sX U.open_ p₁.1 (m - p₁.1) x1) y1 α := by
            intro r₁ r₂ hr₁ hr₂ hq'; subst hr₁; subst hr₂; rfl
          exact (hz (m + 1 - p₁.1) (q' + 1 - (m + 1 - p₁.1)) hq1 hq2 _).symm
        · have hq2 : q' + 1 - (m - p₁.1) = (q' - (m - p₁.1)) + 1 := by omega
          have hz : ∀ (r : ℕ) (hr : r = (q' - (m - p₁.1)) + 1) (hq' : (m - p₁.1) + r = q' + 1),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                x1 (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
                (by omega : (m - p₁.1) + (q' - (m - p₁.1) + 1) = q' + 1)
                x1 ((-1 : ℤ) ^ (p - p₁.1) • cechDiff sX U.open_ (p - p₁.1) (q' - (m - p₁.1)) y1) α := by
            intro r hr hq'; subst hr; rfl
          exact congrArg ((-1 : ℤ) ^ m • ·) (hz (q' + 1 - (m - p₁.1)) hq2 _).symm
      · rw [dif_neg h1, smul_zero]
        have hr1 : (if hq₁ : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ q' + 1 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m + 1 - p₁.1) (p₂ := p - p₁.1)
              (q₂ := q' + 1 - (m + 1 - p₁.1)) (p := p) (q := q' + 1) (by omega) (by omega)
              (totDV sX U m x p₁.1 (m + 1 - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q' + 1 - (m + 1 - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
          split_ifs with h2
          · have hq0 : m + 1 - p₁.1 = 0 := by omega
            have hz : ∀ (r : ℕ) (hr : r = 0) (hq' : r + (q' + 1 - r) = q' + 1),
                cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                  (totDV sX U m x p₁.1 r ⟨by omega⟩) (y (p - p₁.1) (q' + 1 - r) ⟨by omega⟩) α = 0 := by
              intro r hr hq'; subst hr; exact cechCupPiece_zero_left sX U _ _ _ α
            exact hz (m + 1 - p₁.1) hq0 _
          · rfl
        have hr2 : (if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' + 1 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
              (q₂ := q' + 1 - (m - p₁.1)) (p := p) (q := q' + 1) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (totDV sX U n y (p - p₁.1) (q' + 1 - (m - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
          split_ifs with h3
          · have hq0 : q' + 1 - (m - p₁.1) = 0 := by omega
            have hz : ∀ (r : ℕ) (hr : r = 0) (hq' : (m - p₁.1) + r = q' + 1),
                cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                  (x p₁.1 (m - p₁.1) ⟨by omega⟩) (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α = 0 := by
              intro r hr hq'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
            exact hz (q' + 1 - (m - p₁.1)) hq0 _
          · rfl
        rw [hr1, hr2, smul_zero, add_zero]
  rw [hH, hV]
  exact add_add_add_comm _ _ _ _

private lemma secPullback_comp_res_eq {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U₁ U₂ U₃ : X.Opens} {V₁ V₂ V₃ : Y.Opens}
    (hU1 : U₁ ≤ U₂) (hU2 : U₂ ≤ U₃) (hV1 : V₁ ≤ V₂) (hV2 : V₂ ≤ V₃)
    (h1 : U₁ ≤ f ⁻¹ᵁ V₁) (h3 : U₃ ≤ f ⁻¹ᵁ V₃) (p : ℕ) (ω : deRhamSec sY V₃ p) :
    deRhamMap (secPullback hf h1) p (deRhamSecRes sY hV1 p (deRhamSecRes sY hV2 p ω)) =
      deRhamSecRes sX hU1 p (deRhamSecRes sX hU2 p (deRhamMap (secPullback hf h3) p ω)) := by
  change ((deRhamMap (secPullback hf h1) p).comp
        ((deRhamSecRes sY hV1 p).comp (deRhamSecRes sY hV2 p))) ω =
      ((deRhamSecRes sX hU1 p).comp
        ((deRhamSecRes sX hU2 p).comp (deRhamMap (secPullback hf h3) p))) ω
  simp only [deRhamSecRes, ← deRhamMap_comp]
  refine congrArg (fun φ => deRhamMap φ p ω) ?_
  ext a
  change (Y.presheaf.map (homOfLE hV2).op ≫
      Y.presheaf.map (homOfLE hV1).op ≫ f.appLE V₁ U₁ h1).hom a =
    (f.appLE V₃ U₃ h3 ≫
      X.presheaf.map (homOfLE hU2).op ≫ X.presheaf.map (homOfLE hU1).op).hom a
  simp [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private lemma deRhamMap_zsmul_castForm_comp_wedge {A₁ A₂ B₁ C : Type u}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing C]
    [Algebra K A₁] [Algebra K A₂] [Algebra K B₁] [Algebra K C]
    (f₁ : A₁ →ₐ[K] C) (f₂ : A₂ →ₐ[K] A₁) (g : B₁ →ₐ[K] C)
    {p₁ p₂ p : ℕ} (hp : p₁ + p₂ = p) (n : ℤ)
    (a₁ : deRhamModule K A₂ p₁) (a₂ : deRhamModule K A₂ p₂)
    (b₁ : deRhamModule K B₁ p₁) (b₂ : deRhamModule K B₁ p₂)
    (h₁ : deRhamMap f₁ p₁ (deRhamMap f₂ p₁ a₁) = deRhamMap g p₁ b₁)
    (h₂ : deRhamMap f₁ p₂ (deRhamMap f₂ p₂ a₂) = deRhamMap g p₂ b₂) :
    deRhamMap f₁ p (n • castForm (K := K) hp (deRhamMap f₂ (p₁ + p₂) (deRhamWedge K A₂ p₁ p₂ a₁ a₂))) =
      n • castForm (K := K) hp (deRhamMap g (p₁ + p₂) (deRhamWedge K B₁ p₁ p₂ b₁ b₂)) := by
  subst hp
  dsimp only [castForm]
  rw [LinearMap.id_apply, LinearMap.id_apply, map_zsmul, deRhamMap_wedge, deRhamMap_wedge,
      deRhamMap_wedge, h₁, h₂]

private lemma cechCup_pullback_piece {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sY V.open_ p₁ q₁) (y : cechObj sY V.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m)
    (hα : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α)) :
    deRhamMap (secPullback hf hα) p (cechCupPiece sY V hp hq x y (ρ ∘ α)) =
      cechCupPiece sX U hp hq
        (fun γ => deRhamMap (secPullback hf (U := V.inter (ρ ∘ γ)) (fun _ hz =>
            (mem_opensInter _ _ _).mpr fun k => hρ (γ k) (opensInter_le U.open_ γ k hz))) p₁ (x (ρ ∘ γ)))
        (fun γ => deRhamMap (secPullback hf (U := V.inter (ρ ∘ γ)) (fun _ hz =>
            (mem_opensInter _ _ _).mpr fun k => hρ (γ k) (opensInter_le U.open_ γ k hz))) p₂ (y (ρ ∘ γ)))
        α := by
  have hq_eq : q₁ + q₂ + 1 = q + 1 := by omega
  let γU : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr hq_eq
  let γV : Fin (q₁ + q₂ + 1) → Fin V.m := (ρ ∘ α) ∘ finCongr hq_eq
  have hγU : U.inter α ≤ U.inter γU := le_of_eq (opensInter_finCongr U.open_ α hq_eq)
  have hγV : V.inter (ρ ∘ α) ≤ V.inter γV := le_of_eq (opensInter_finCongr V.open_ (ρ ∘ α) hq_eq)
  have hfrontU : U.inter γU ≤ U.inter (γU ∘ awFront q₁ q₂) := opensInter_le_awFront U.open_ γU
  have hbackU : U.inter γU ≤ U.inter (γU ∘ awBack q₁ q₂) := opensInter_le_awBack U.open_ γU
  have hfrontV : V.inter γV ≤ V.inter (γV ∘ awFront q₁ q₂) := opensInter_le_awFront V.open_ γV
  have hbackV : V.inter γV ≤ V.inter (γV ∘ awBack q₁ q₂) := opensInter_le_awBack V.open_ γV
  have hpb_front : U.inter (γU ∘ awFront q₁ q₂) ≤ f ⁻¹ᵁ V.inter (γV ∘ awFront q₁ q₂) :=
    fun z hz => (mem_opensInter _ _ _).mpr fun k => hρ _ (opensInter_le U.open_ _ k hz)
  have hpb_back : U.inter (γU ∘ awBack q₁ q₂) ≤ f ⁻¹ᵁ V.inter (γV ∘ awBack q₁ q₂) :=
    fun z hz => (mem_opensInter _ _ _).mpr fun k => hρ _ (opensInter_le U.open_ _ k hz)
  exact deRhamMap_zsmul_castForm_comp_wedge (K := K)
    (secPullback hf hα) (secRes sY hγV) (secRes sX hγU) hp ((-1 : ℤ) ^ (q₁ * p₂))
    (deRhamSecRes sY hfrontV p₁ (x (γV ∘ awFront q₁ q₂)))
    (deRhamSecRes sY hbackV p₂ (y (γV ∘ awBack q₁ q₂)))
    (deRhamSecRes sX hfrontU p₁ (deRhamMap (secPullback hf hpb_front) p₁ (x (γV ∘ awFront q₁ q₂))))
    (deRhamSecRes sX hbackU p₂ (deRhamMap (secPullback hf hpb_back) p₂ (y (γV ∘ awBack q₁ q₂))))
    (secPullback_comp_res_eq sX hf hγU hfrontU hγV hfrontV hα hpb_front p₁ _)
    (secPullback_comp_res_eq sX hf hγU hbackU hγV hbackV hα hpb_back p₂ _)

/-- Naturality of `cechCup` under `pullbackChainMap` (hence also under `refinementMap`). -/
lemma cechCup_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamBicomplex sY V).totObj m)
    (y : (cechDeRhamBicomplex sY V).totObj n) :
    (pullbackChainMap hf U V ρ hρ).f (Int.ofNat (m + n)) (cechCup sY V m n x y) =
      cechCup sX U m n
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat n) y) := by
  funext p q h α
  have hd : p + q = m + n := h.down
  have hα : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) :=
    fun z hz => (mem_opensInter _ _ _).mpr fun k => hρ (α k) (opensInter_le U.open_ α k hz)
  change deRhamMap (secPullback hf hα) p (∑ p₁ : Fin (p + 1), _) = ∑ p₁ : Fin (p + 1), _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  split_ifs with hq₁
  · exact cechCup_pullback_piece sX hf U V ρ hρ (by omega) (by omega)
      (x p₁.1 (m - p₁.1) ⟨by omega⟩) (y (p - p₁.1) (q - (m - p₁.1)) ⟨by omega⟩) α hα
  · exact map_zero _

end CupProductProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.OperationsCupBundle.{u} where
  cechCup_totD := @HodgeComputer.CechDeRham.cechCup_totD.{u}
  cechCup_pullback := fun {_} _ {_ _} sX {_ _} hf U V ρ hρ m n x y =>
    @HodgeComputer.CechDeRham.cechCup_pullback.{u} _ _ _ sX _ _ _ hf U V ρ hρ m n x y
