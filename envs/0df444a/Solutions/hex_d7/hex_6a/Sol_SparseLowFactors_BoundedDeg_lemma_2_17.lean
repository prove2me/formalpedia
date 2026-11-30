-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.lemma_2_17
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:53:06.784398+00:00
-- url     : https://prove2.me/submissions/f6a865d8-68e7-48b6-b7b0-560ab40b8930

import Mathlib
import Definitions.hex_07.hex_68.Def_SparseLowFactors_BoundedDeg_Sylvester

open Polynomial

section -- SylvGcd


open Polynomial
open scoped Polynomial

namespace SylvGcd

variable {K : Type*} [Field K]

private lemma mul_mem_degreeLT_iff (a t : K[X]) (ha : a ≠ 0) (k : ℕ) :
    a * t ∈ degreeLT K (a.natDegree + k) ↔ t ∈ degreeLT K k := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero ha ht),
      ← natDegree_lt_iff_degree_lt ht,
      natDegree_mul ha ht, Nat.add_lt_add_iff_left]

open Classical in
/-- The nullity of the Sylvester matrix of two nonzero polynomials is the degree of
their gcd. The size and the two blocks use the actual degrees of the input polynomials. -/
theorem natDegree_gcd_eq_sub_rank (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).natDegree =
      p.natDegree + q.natDegree - (Polynomial.sylvester p q p.natDegree q.natDegree).rank := by
  classical
  let d := EuclideanDomain.gcd p q
  obtain ⟨a, ha⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b, hb⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd : d ≠ 0 := fun h => hp (by simp [ha, h])
  have ha0 : a ≠ 0 := fun h => hp (by simp [ha, h])
  have hb0 : b ≠ 0 := fun h => hq (by simp [hb, h])
  have hda : p.natDegree = a.natDegree + d.natDegree := by
    rw [ha, mul_comm, natDegree_mul ha0 hd]
  have hdb : q.natDegree = b.natDegree + d.natDegree := by
    rw [hb, mul_comm, natDegree_mul hb0 hd]
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hd
    rw [mul_add]
    calc
      d * (EuclideanDomain.gcdA p q * a) + d * (EuclideanDomain.gcdB p q * b) =
          p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
            rw [ha, hb]
            ring
      _ = d * 1 := by simpa [d] using (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  let S := Polynomial.sylvesterMap p q le_rfl le_rfl
  let T : degreeLT K d.natDegree →ₗ[K] degreeLT K p.natDegree × degreeLT K q.natDegree :=
    { toFun := fun t ↦
        (⟨a * t, by
            rw [hda]
            exact (mul_mem_degreeLT_iff a t ha0 d.natDegree).mpr t.property⟩,
          ⟨-(b * t), by
            rw [hdb]
            exact (degreeLT K _).neg_mem ((mul_mem_degreeLT_iff b t hb0 d.natDegree).mpr t.property)⟩)
      map_add' := by
        intro x y
        apply Prod.ext <;> apply Subtype.ext <;> change _ = _
        · change a * ((x : K[X]) + y) = a * (x : K[X]) + a * (y : K[X])
          rw [mul_add]
        · change -(b * ((x : K[X]) + y)) = -(b * (x : K[X])) + -(b * (y : K[X]))
          rw [mul_add, neg_add]
      map_smul' := by
        intro c x
        apply Prod.ext <;> apply Subtype.ext <;> change _ = _
        · simp [Algebra.smul_def]
          ring
        · simp [Algebra.smul_def]
          ring }
  have hT : ∀ t, T t ∈ LinearMap.ker S := by
    intro t
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change p * -(b * (t : K[X])) + q * (a * (t : K[X])) = 0
    rw [ha, hb]
    ring
  let U := T.codRestrict (LinearMap.ker S) hT
  have hUinj : Function.Injective U := by
    intro x y h
    apply Subtype.ext
    apply mul_left_cancel₀ ha0
    exact congrArg (fun z : LinearMap.ker S => (z.val.1 : K[X])) h
  have cancelGcd (x y : K[X]) (h : p * y + q * x = 0) : a * y + b * x = 0 := by
    rw [ha, hb, mul_assoc, mul_assoc, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have hUsurj : Function.Surjective U := by
    rintro ⟨⟨x, y⟩, hxy⟩
    have hc : p * (y : K[X]) + q * (x : K[X]) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hxy)
    have he : a * (y : K[X]) + b * (x : K[X]) = 0 := cancelGcd x y hc
    have hdvd : a ∣ (x : K[X]) := hcop.dvd_of_dvd_mul_left (by
      rw [eq_neg_of_add_eq_zero_right he, ← mul_neg]
      exact dvd_mul_right a (-(y : K[X])))
    obtain ⟨t, ht⟩ := hdvd
    have htdeg : t ∈ degreeLT K d.natDegree := (mul_mem_degreeLT_iff a t ha0 _).mp (by
      rw [← hda, ← ht]
      exact x.property)
    refine ⟨⟨t, htdeg⟩, Subtype.ext (Prod.ext (Subtype.ext ht.symm) (Subtype.ext ?_))⟩
    have hy : a * (y : K[X]) = a * -(b * t) := calc
      _ = -(b * (x : K[X])) := eq_neg_of_add_eq_zero_left he
      _ = _ := by rw [ht]; ring
    exact (mul_left_cancel₀ ha0 hy).symm
  let e := LinearEquiv.ofBijective U ⟨hUinj, hUsurj⟩
  have hk : Module.finrank K (LinearMap.ker S) = d.natDegree := by
    rw [← e.finrank_eq, Module.finrank_eq_card_basis (degreeLT.basis K _), Fintype.card_fin]
  have hr : (Polynomial.sylvester p q p.natDegree q.natDegree).rank =
      Module.finrank K (LinearMap.range S) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _) (degreeLT.basisProd K _ _),
      ← Polynomial.toMatrix_sylvesterMap' p q le_rfl le_rfl, degreeLT.basisProd,
      Matrix.toLin_toMatrix]
  have h := LinearMap.finrank_range_add_finrank_ker S
  rw [hk, ← hr, Module.finrank_eq_card_basis (degreeLT.basisProd K _ _), Fintype.card_fin] at h
  change d.natDegree = _
  omega

end SylvGcd

end

section -- SylvGcdPaper


open Polynomial

namespace SparseLowFactors.BoundedDeg

private theorem syl_eq_reverse_sylvester {R : Type*} [Semiring R]
    (f g : Polynomial R) (m n : ℕ) :
    syl f g m n = (Polynomial.sylvester f g m n).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  change syl f g m n i j.rev = Polynomial.sylvester f g m n i.rev j.rev.rev
  rw [Fin.rev_rev]
  have hi := i.isLt
  induction j using Fin.addCases with
  | left j =>
    have hj := j.isLt
    simp only [syl, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc,
      Fin.val_rev, Fin.val_castAdd]
    rw [if_neg (show ¬(m + n - ((j : ℕ) + 1) < n) by omega)]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | right j =>
    have hj := j.isLt
    simp only [syl, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
      Fin.val_rev, Fin.val_natAdd]
    rw [if_pos (show m + n - (m + (j : ℕ) + 1) < n by omega)]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

open Classical in
theorem lemma217_sylvester_nullity (F : Type) [Field F] (f g : Polynomial F)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    Module.finrank F (LinearMap.ker (Matrix.toLin' (sylv f g))) =
      (EuclideanDomain.gcd f g).natDegree := by
  have hrank : (sylv f g).rank = (Polynomial.sylvester f g f.natDegree g.natDegree).rank := by
    rw [sylv, syl_eq_reverse_sylvester, Matrix.rank_submatrix]
  have hrank_nullity :
      (sylv f g).rank + Module.finrank F (LinearMap.ker (Matrix.toLin' (sylv f g))) =
        f.natDegree + g.natDegree := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (sylv f g))
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h
  have hgcd := SylvGcd.natDegree_gcd_eq_sub_rank f g hf hg
  rw [← hrank] at hgcd
  omega

end SparseLowFactors.BoundedDeg

end

namespace SparseLowFactors.BoundedDeg

open Classical in
theorem _root_.solution (F : Type) [Field F] (f g : Polynomial F) (hf : f ≠ 0) (hg : g ≠ 0) :
    Module.finrank F (LinearMap.ker (Matrix.toLin' (sylv f g))) = (EuclideanDomain.gcd f g).natDegree := lemma217_sylvester_nullity F f g hf hg

end SparseLowFactors.BoundedDeg
