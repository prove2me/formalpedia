-- Prove2me | solution 1 for KingmanSubadditive.Ulam.fieldExp_indep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:05.273073+00:00
-- url     : https://prove2.me/submissions/a1487966-d090-488e-a629-f87029bf332e

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

open KingmanSubadditive.Ulam

lemma FEI_split {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (f : Bool → ℝ)
    (H : (ι → Bool) → ℝ) :
    ∑ ω : ι → Bool, (∏ c, f (ω c)) * H ω =
      ∑ x : {i // i ∈ A} → Bool, ∑ y : {i // i ∉ A} → Bool,
        ((∏ c, f (x c)) * (∏ c, f (y c))) *
          H ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Bool)).symm (x, y)) := by
  rw [← Fintype.sum_prod_type']
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Bool)).symm.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => c ∈ A)]
  congr 1
  · exact Finset.prod_congr (by ext; simp) (fun c _ => by
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, c.2])
  · exact Finset.prod_congr (by ext; simp) (fun c _ => by
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, c.2])

lemma FEI_total {κ : Type*} [Fintype κ] [DecidableEq κ] (f : Bool → ℝ) (hf : f true + f false = 1) :
    ∑ y : κ → Bool, ∏ c, f (y c) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : κ) (b : Bool) => f b)]
  simp [hf]

theorem solution (W : ℕ) (p : ℝ) (A B : Finset (Fin W × Fin W)) (hAB : Disjoint A B)
    (F G : GridConfig W → ℝ)
    (hF : ∀ ω ω' : GridConfig W, (∀ c ∈ A, ω c = ω' c) → F ω = F ω')
    (hG : ∀ ω ω' : GridConfig W, (∀ c ∈ B, ω c = ω' c) → G ω = G ω') :
    fieldExp W p (fun ω => F ω * G ω) = fieldExp W p F * fieldExp W p G := by
  classical
  set f : Bool → ℝ := fun b => if b then p else 1 - p with hfdef
  have hf : f true + f false = 1 := by simp [hfdef]
  have hw : ∀ ω : GridConfig W, fieldWeight p ω = ∏ c, f (ω c) := fun ω => rfl
  set e := Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ : Fin W × Fin W => Bool) with he
  -- default parts
  let x0 : {i // i ∈ A} → Bool := fun _ => false
  let y0 : {i // i ∉ A} → Bool := fun _ => false
  have hFx : ∀ x y, F (e.symm (x, y)) = F (e.symm (x, y0)) := by
    intro x y
    apply hF
    intro c hc
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hc]
  have hGy : ∀ x y, G (e.symm (x, y)) = G (e.symm (x0, y)) := by
    intro x y
    apply hG
    intro c hc
    have hcA : c ∉ A := fun h => Finset.disjoint_left.1 hAB h hc
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hcA]
  have T1 := FEI_total (κ := {i // i ∈ A}) f hf
  have T2 := FEI_total (κ := {i // i ∉ A}) f hf
  unfold fieldExp
  simp only [hw]
  rw [FEI_split A f, FEI_split A f F, FEI_split A f G]
  simp only [← he]
  -- LHS
  have L : ∑ x : {i // i ∈ A} → Bool, ∑ y : {i // i ∉ A} → Bool,
      ((∏ c, f (x c)) * (∏ c, f (y c))) * (F (e.symm (x, y)) * G (e.symm (x, y))) =
      (∑ x : {i // i ∈ A} → Bool, (∏ c, f (x c)) * F (e.symm (x, y0))) *
      (∑ y : {i // i ∉ A} → Bool, (∏ c, f (y c)) * G (e.symm (x0, y))) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [hFx x y, hGy x y]; ring
  have RF : ∑ x : {i // i ∈ A} → Bool, ∑ y : {i // i ∉ A} → Bool,
      ((∏ c, f (x c)) * (∏ c, f (y c))) * F (e.symm (x, y)) =
      ∑ x : {i // i ∈ A} → Bool, (∏ c, f (x c)) * F (e.symm (x, y0)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ∀ y, ((∏ c, f (x c)) * (∏ c, f (y c))) * F (e.symm (x, y)) =
        ((∏ c, f (x c)) * F (e.symm (x, y0))) * (∏ c, f (y c)) := by
      intro y; rw [hFx x y]; ring
    simp only [this, ← Finset.mul_sum, T2, mul_one]
  have RG : ∑ x : {i // i ∈ A} → Bool, ∑ y : {i // i ∉ A} → Bool,
      ((∏ c, f (x c)) * (∏ c, f (y c))) * G (e.symm (x, y)) =
      ∑ y : {i // i ∉ A} → Bool, (∏ c, f (y c)) * G (e.symm (x0, y)) := by
    have : ∀ x y, ((∏ c, f (x c)) * (∏ c, f (y c))) * G (e.symm (x, y)) =
        (∏ c, f (x c)) * ((∏ c, f (y c)) * G (e.symm (x0, y))) := by
      intro x y; rw [hGy x y]; ring
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, T1, one_mul]
  rw [L, RF, RG]
