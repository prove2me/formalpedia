-- Prove2me | solution 2 for IntegerRootsFN.Main.elementary_search_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T19:09:24.852869+00:00
-- url     : https://prove2.me/submissions/3dcddba0-a95b-4a37-b1c9-9d1958d73950

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Definitions.hex_c7.hex_a0.Def_IntegerRootsFN_Main_Binary
import Definitions.hex_dc.hex_b4.Def_IntegerRootsFN_Main_ElementarySearch

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial
open scoped BigOperators

/-- Substituting the square recovers the signed product with the reflected polynomial. -/
theorem graeffe_comp_X_sq (p : Polynomial ℤ) :
    (graeffe p).comp (X ^ 2) = C ((-1 : ℤ) ^ p.natDegree) * (p * p.comp (-X)) := by
  let q := C ((-1 : ℤ) ^ p.natDegree) * (p * p.comp (-X))
  change (graeffe p).comp (X ^ 2) = q
  have hdeg : q.natDegree ≤ 2 * p.natDegree := by
    calc
      q.natDegree ≤ (p * p.comp (-X)).natDegree := natDegree_C_mul_le _ _
      _ ≤ p.natDegree + (p.comp (-X)).natDegree := natDegree_mul_le
      _ = 2 * p.natDegree := by rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, two_mul]
  have hreflect : q.comp (-X) = q := by
    simp only [q, mul_comp, C_comp, comp_neg_X_comp_neg_X]
    rw [mul_comm (p.comp (-X)) p]
  have hneg : -(X : Polynomial ℤ) = C (-1) * X := by simp
  ext n
  have hcoeff : ∀ j : ℕ, q.coeff (2 * j) =
      (-1 : ℤ) ^ p.natDegree * (p * p.comp (-X)).coeff (2 * j) :=
    fun _ => coeff_C_mul _
  simp_rw [graeffe, ← hcoeff, sum_comp, monomial_comp, ← pow_mul,
    C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial]
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [Finset.sum_eq_single j, if_pos rfl]
    · intro i _ hij
      exact if_neg (by omega)
    · intro hj
      rw [Finset.mem_range] at hj
      rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
  · have hodd : q.coeff (2 * j + 1) = 0 := by
      have h := congrArg (fun r : Polynomial ℤ => r.coeff (2 * j + 1)) hreflect
      change (q.comp (-X)).coeff (2 * j + 1) = q.coeff (2 * j + 1) at h
      have hsign : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      rw [hneg, comp_C_mul_X_coeff, hsign] at h
      omega
    rw [hodd]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

/-- Graeffe sends a complex root to its square. -/
theorem graeffe_isRoot_sq {p : Polynomial ℤ} {z : ℂ} (hz : (complexify p).IsRoot z) :
    (complexify (graeffe p)).IsRoot (z ^ 2) := by
  rw [IsRoot.def, complexify, eval_map] at hz ⊢
  have h := congrArg (fun q : Polynomial ℤ => q.eval₂ (Int.castRingHom ℂ) z)
    (graeffe_comp_X_sq p)
  simpa only [eval₂_comp, eval₂_X_pow, eval₂_mul, eval₂_C, hz, zero_mul, mul_zero] using h

/-- After `k` Graeffe steps a complex root is raised to `2 ^ k`. -/
theorem graeffe_iterate_isRoot {p : Polynomial ℤ} {z : ℂ} (k : ℕ)
    (hz : (complexify p).IsRoot z) :
    (complexify (graeffe^[k] p)).IsRoot (z ^ (2 ^ k)) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ (2 : ℕ), pow_mul]
      exact graeffe_isRoot_sq ih

private theorem not_isRoot_of_constant_dominates {q : Polynomial ℤ} {w : ℂ}
    (hw : ‖w‖ ≤ 1)
    (hdominance : (∑ j ∈ Finset.range q.natDegree, |q.coeff (j + 1)|) < |q.coeff 0|) :
    ¬ (complexify q).IsRoot w := by
  intro hroot
  let tail : ℂ := ∑ j ∈ Finset.range q.natDegree, (q.coeff (j + 1) : ℂ) * w ^ (j + 1)
  have htail : tail = -(q.coeff 0 : ℂ) := by
    rw [IsRoot.def, complexify, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ'] at hroot
    simp only [pow_zero, mul_one] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have hbound : ‖tail‖ ≤ ((∑ j ∈ Finset.range q.natDegree, |q.coeff (j + 1)| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Int.cast_abs, ← Complex.norm_intCast]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  rw [htail, norm_neg, Complex.norm_intCast, ← Int.cast_abs] at hbound
  exact (not_le_of_gt hdominance) (by exact_mod_cast hbound)

/-- A successful emptiness test excludes complex roots from the entire closed disc. -/
theorem radius_lt_norm_sub_of_testEmpty {g : Polynomial ℤ} {d : ℕ} {m R : ℤ}
    (htest : testEmpty g d m R = true) {z : ℂ}
    (hz : (complexify g).IsRoot z) : (R : ℝ) < ‖z - (m : ℂ)‖ := by
  by_contra hdist
  have hnear := le_of_not_gt hdist
  let w : ℂ := (z - (m : ℂ)) / (R : ℂ)
  have ⟨hw, haffine⟩ : ‖w‖ ≤ 1 ∧ (m : ℂ) + (R : ℂ) * w = z := by
    by_cases hR : 0 < R
    · have hRreal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hRcomplex : (R : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hR)
      constructor
      · change ‖(z - (m : ℂ)) / (R : ℂ)‖ ≤ 1
        rwa [norm_div, Complex.norm_intCast, abs_of_pos hRreal, div_le_iff₀ hRreal, one_mul]
      · change (m : ℂ) + (R : ℂ) * ((z - (m : ℂ)) / (R : ℂ)) = z
        rw [mul_comm (R : ℂ), div_mul_cancel₀ _ hRcomplex, add_comm (m : ℂ), sub_add_cancel]
    · have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := (norm_nonneg _).trans hnear
      have hRzero : R = 0 := le_antisymm (le_of_not_gt hR) (by exact_mod_cast hRnonneg)
      have hnorm : ‖z - (m : ℂ)‖ ≤ 0 := by simpa [hRzero] using hnear
      have hz_eq : z = (m : ℂ) := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
      simp [w, hRzero, hz_eq]
  have hshift : (complexify (g.comp (C m + C R * X))).IsRoot w := by
    rw [IsRoot.def, complexify, eval_map] at hz ⊢
    simp only [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    change g.eval₂ (Int.castRingHom ℂ) ((m : ℂ) + (R : ℂ) * w) = 0
    rwa [haffine]
  have hroot : (complexify (testPolynomial g d m R)).IsRoot (w ^ (2 ^ graeffeCount d)) :=
    graeffe_iterate_isRoot (graeffeCount d) hshift
  have hunit : ‖w ^ (2 ^ graeffeCount d)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  exact not_isRoot_of_constant_dominates hunit (of_decide_eq_true htest) hroot

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial Finset

private theorem truncate_coeff_top (f : Polynomial ℤ) (n b : ℕ) :
    (truncate f n b).coeff (min n b) = f.coeff n := by
  have hd : n - min n b + min n b = n := Nat.sub_add_cancel (min_le_left n b)
  simp [truncate, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hd]

private theorem eq_low_add_truncate {f : Polynomial ℤ} {n b : ℕ} (hf : f.natDegree = n) :
    f = (∑ j ∈ range (n - min n b), monomial j (f.coeff j)) +
      X ^ (n - min n b) * truncate f n b := by
  have hd : n - min n b + (min n b + 1) = n + 1 := by omega
  rw [truncate, Finset.mul_sum]
  simp_rw [X_pow_mul_monomial, Nat.add_comm _ (n - min n b)]
  rw [← Finset.sum_range_add, hd]
  exact f.as_sum_range' _ (by omega)

private theorem abs_low_sum_le {f : Polynomial ℤ} {r A : ℤ} (k : ℕ)
    (hA : ∀ j : ℕ, |f.coeff j| ≤ A) :
    |∑ j ∈ range k, f.coeff j * r ^ j| ≤ A * ∑ j ∈ range k, |r| ^ j := by
  calc
    _ ≤ ∑ j ∈ range k, |f.coeff j * r ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, A * |r| ^ j := by
      simp only [abs_mul, abs_pow]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (by positivity)
    _ = _ := (Finset.mul_sum ..).symm

/-- Every integer root fits in the initial search radius. -/
theorem root_abs_le_initial_radius {f : Polynomial ℤ} {n b : ℕ} (hf : Valid f n b)
    {r : ℤ} (hr : f.IsRoot r) : |r| ≤ (2 : ℤ) ^ b := by
  rcases hf with ⟨_, _, hdegree, hlead, hcoeff⟩
  by_contra! hlarge
  have htail := abs_low_sum_le (f := f) (r := r) (A := |r| - 1) n
    (fun j => by have := hcoeff j; omega)
  rw [mul_geom_sum] at htail
  have heval : f.eval r = (∑ j ∈ range n, f.coeff j * r ^ j) + f.coeff n * r ^ n := by
    rw [eval_eq_sum_range, hdegree, Finset.sum_range_succ]
  rw [IsRoot.def, heval, add_eq_zero_iff_eq_neg] at hr
  rw [hr, abs_neg, abs_mul, abs_pow] at htail
  have htop : |r| ^ n ≤ |f.coeff n| * |r| ^ n :=
    le_mul_of_one_le_left (by positivity) (Int.one_le_abs hlead)
  omega

/-- A large integer root lies at distance strictly less than two from a root of the truncation. -/
theorem exists_truncate_root_near {f : Polynomial ℤ} {n b : ℕ} (hf : Valid f n b)
    {r : ℤ} (hr : f.IsRoot r) (hr₂ : 2 ≤ |r|) :
    ∃ α : ℂ, (complexify (truncate f n b)).IsRoot α ∧ ‖α - (r : ℂ)‖ < 2 := by
  rcases hf with ⟨_, _, hdegree, hlead, hcoeff⟩
  by_cases hnb : n ≤ b
  · have hfull : truncate f n b = f := by
      simpa [min_eq_left hnb] using (eq_low_add_truncate (b := b) hdegree).symm
    refine ⟨(r : ℂ), ?_, by simp⟩
    simpa [hfull, IsRoot.def, complexify, eval_intCast_map] using hr
  have hd : min n b = b := min_eq_right (by omega)
  let g := truncate f n b
  let p := complexify g
  have hgcoeff : g.coeff b = f.coeff n := by simpa [hd, g] using truncate_coeff_top f n b
  have hgdegree : g.natDegree = b := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hgcoeff.symm ▸ hlead)
    simp only [g, truncate, hd]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have hpdegree : p.natDegree = b := by
    change (g.map (Int.castRingHom ℂ)).natDegree = b
    rw [natDegree_map_eq_of_injective Int.cast_injective, hgdegree]
  have hplead : p.leadingCoeff = (f.coeff n : ℂ) := by
    rw [leadingCoeff, hpdegree]
    change (g.map (Int.castRingHom ℂ)).coeff b = _
    rw [coeff_map, hgcoeff]
    rfl
  have hleadnorm : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    rw [hplead, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hlead
  have hsplit := congrArg (eval r) (eq_low_add_truncate (b := b) hdegree)
  change f.eval r = _ at hsplit
  simp only [hd, eval_add, eval_finsetSum, eval_monomial, eval_mul, eval_pow, eval_X] at hsplit
  have htail : |r| ^ (n - b) * |g.eval r| = |∑ j ∈ range (n - b), f.coeff j * r ^ j| := by
    have heval := hsplit.symm.trans hr
    rw [add_comm, add_eq_zero_iff_eq_neg] at heval
    simpa only [abs_mul, abs_pow, abs_neg] using congrArg (fun x : ℤ => |x|) heval
  have hgeom : (∑ j ∈ range (n - b), |r| ^ j) < |r| ^ (n - b) := by
    calc
      _ = 1 * (∑ j ∈ range (n - b), |r| ^ j) := (one_mul _).symm
      _ ≤ (|r| - 1) * ∑ j ∈ range (n - b), |r| ^ j := by
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = |r| ^ (n - b) - 1 := mul_geom_sum _ _
      _ < |r| ^ (n - b) := by omega
  have hsmall : |g.eval r| < (2 : ℤ) ^ b := by
    apply lt_of_mul_lt_mul_left (a := |r| ^ (n - b)) _ (by positivity)
    calc
      _ = |∑ j ∈ range (n - b), f.coeff j * r ^ j| := htail
      _ ≤ (2 : ℤ) ^ b * ∑ j ∈ range (n - b), |r| ^ j :=
        abs_low_sum_le _ (fun j => (hcoeff j).le)
      _ < (2 : ℤ) ^ b * |r| ^ (n - b) := mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = _ := mul_comm _ _
  have hsmallComplex : ‖p.eval (r : ℂ)‖ < (2 : ℝ) ^ b := by
    change ‖(g.map (Int.castRingHom ℂ)).eval (r : ℂ)‖ < _
    rw [eval_intCast_map]
    change ‖((g.eval r : ℤ) : ℂ)‖ < _
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast hsmall
  by_contra! hfar
  have hs : p.Splits := IsAlgClosed.splits p
  have hprod : (2 : ℝ) ^ b ≤ (p.roots.map fun α => ‖(r : ℂ) - α‖).prod := by
    have h := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ => (2 : ℝ))
      (fun α => ‖(r : ℂ) - α‖) (by intros; positivity) (fun α hα => by
        rw [norm_sub_rev]
        exact hfar α (isRoot_of_mem_roots hα))
    simpa [Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, hpdegree] using h
  change (2 : ℝ) ^ b ≤ (p.roots.map fun α => (normHom : ℂ →*₀ ℝ) ((r : ℂ) - α)).prod at hprod
  rw [p.roots.prod_hom' (normHom : ℂ →*₀ ℝ) (fun α : ℂ => (r : ℂ) - α)] at hprod
  change (2 : ℝ) ^ b ≤ ‖(p.roots.map fun α => (r : ℂ) - α).prod‖ at hprod
  apply (not_le_of_gt hsmallComplex)
  rw [hs.eval_eq_prod_roots, norm_mul]
  exact hprod.trans (le_mul_of_one_le_left (norm_nonneg _) hleadnorm)

end IntegerRootsFN.Main

namespace IntegerRootsFN.Main

open Polynomial

/-- A surviving radius-`2^fuel` centre has a child that still contains the integer. -/
theorem mem_searchScales_of_kept (g : Polynomial ℤ) (d fuel : ℕ) (r : ℤ)
    (keep : ∀ (m : ℤ) (h : ℕ), |r-m| ≤ (h : ℤ) → testEmpty g d m ((h : ℤ)+2) = false)
    (centers : List ℤ) (m : ℤ) (hm : m ∈ centers) (hr : |r-m| ≤ ((2^fuel : ℕ) : ℤ)) :
    r ∈ searchScales g d fuel (2^fuel) centers := by
  induction fuel generalizing centers m with
  | zero =>
    have hg := keep m (2^0) hr
    have hkept : m ∈ centers.filter (fun a => !(testEmpty g d a ((((2:ℕ)^0) : ℤ)+2))) :=
      List.mem_filter.mpr ⟨hm, by simpa only [Nat.cast_pow, Nat.cast_ofNat, Bool.not_false] using congrArg (! ·) hg⟩
    rw [searchScales, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨m,hkept,?_⟩
    simp only [pow_zero, Nat.cast_one] at hr
    have h := abs_le.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  | succ j ih =>
    have hg := keep m (2^(j+1)) hr
    have hkept : m ∈ centers.filter (fun a => !(testEmpty g d a ((((2:ℕ)^(j+1)) : ℤ)+2))) :=
      List.mem_filter.mpr ⟨hm, by simpa only [Nat.cast_pow, Nat.cast_ofNat, Bool.not_false] using congrArg (! ·) hg⟩
    have hdiv : (2 : ℕ)^(j+1) / 2 = 2^j := by rw [pow_succ]; omega
    have hb : (((2 : ℕ)^(j+1)) : ℤ) = 2 * (((2 : ℕ)^j) : ℤ) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [searchScales, hdiv]
    have h := abs_le.mp hr
    by_cases hside : r ≤ m
    · apply ih _ (m - ((((2 : ℕ)^j)) : ℤ))
      · exact List.mem_flatMap.mpr ⟨m,hkept,by simp⟩
      · rw [abs_le]
        omega
    · apply ih _ (m + ((((2 : ℕ)^j)) : ℤ))
      · exact List.mem_flatMap.mpr ⟨m,hkept,by simp⟩
      · rw [abs_le]
        omega

/-- Proximity to a root of the truncated polynomial keeps every containing centre. -/
theorem searchCandidates_of_proximity (f : Polynomial ℤ) (n b : ℕ) (r : ℤ)
    (hr : |r| ≤ (2 : ℤ)^b)
    (nearby : ∃ α : ℂ, (complexify (truncate f n b)).IsRoot α ∧ ‖α-(r : ℂ)‖ < 2)
    (excluded : ∀ (m R : ℤ), 1 ≤ R → testEmpty (truncate f n b) (min n b) m R = true →
      ∀ α : ℂ, (complexify (truncate f n b)).IsRoot α → (R : ℝ) < ‖α-(m : ℂ)‖) :
    r ∈ searchCandidates f n b := by
  obtain ⟨α,hα,hn⟩ := nearby
  unfold searchCandidates
  refine mem_searchScales_of_kept _ _ b r ?_ [0] 0 (by simp) ?_
  · intro m h hm
    cases he : testEmpty (truncate f n b) (min n b) m ((h:ℤ)+2) with
    | false => rfl
    | true =>
      exfalso
      have hlo : (((h : ℤ)+2 : ℤ) : ℝ) < ‖α-(m : ℂ)‖ :=
        excluded m _ (by omega) he α hα
      have htri : ‖α-(m : ℂ)‖ ≤ ‖α-(r : ℂ)‖ + ‖(r : ℂ)-(m : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hdist : ‖(r : ℂ)-(m : ℂ)‖ ≤ (h : ℝ) := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast hm
      push_cast at hlo
      linarith
  · rw [sub_zero]
    exact_mod_cast hr

end IntegerRootsFN.Main

set_option autoImplicit false

open IntegerRootsFN.Main

theorem solution :
    ∀ (n b : ℕ) (f : Polynomial ℤ), Valid f n b →
      ∀ r : ℤ, f.IsRoot r → 2 ≤ |r| → r ∈ searchCandidates f n b := by
  intro n b f hf r hr hlarge
  exact searchCandidates_of_proximity f n b r (root_abs_le_initial_radius hf hr)
    (exists_truncate_root_near hf hr hlarge)
    (fun _ _ _ htest _ hroot => radius_lt_norm_sub_of_testEmpty htest hroot)

#print axioms solution
