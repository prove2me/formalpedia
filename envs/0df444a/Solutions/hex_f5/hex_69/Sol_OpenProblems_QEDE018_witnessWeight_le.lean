-- Prove2me | solution 1 for OpenProblems.QEDE018.witnessWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:20:20.999031+00:00
-- url     : https://prove2.me/submissions/f637e439-739e-4931-b889-5832b9e6fe49

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

namespace OpenProblems.QEDE018
noncomputable section

/-- Rectangular coordinates with a horizontal shift at the top boundary. -/
private structure PairGrid {a : ℕ} (t0 : Fin a) (p : Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) where
  h : ℕ
  d : ℕ
  hh : 0 < h
  hd : 0 < d
  k : Fin d
  e : Fin h × Fin d ≃ Fin a
  hm : h * d = a
  hz : e (⟨0, hh⟩, ⟨0, hd⟩) = t0
  hr : ∀ (j : Fin h) (i : Fin d),
    p.1 (e (j, i)) = e (j, ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩)
  hu : ∀ (j : Fin h) (i : Fin d),
    p.2 (e (j, i)) = if hj : j.val + 1 < h then e (⟨j.val + 1, hj⟩, i)
      else e (⟨0, hh⟩, ⟨(i.val + k.val) % d, Nat.mod_lt _ hd⟩)

/-- Every integer power of a finite permutation is a natural power. -/
private lemma exists_nat_power {a : ℕ} (p : Equiv.Perm (Fin a)) (z : ℤ) :
    ∃ n : ℕ, p ^ n = p ^ z := by
  have hp : 0 < orderOf p := orderOf_pos p
  have hz : 0 ≤ z % (orderOf p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  refine ⟨(z % (orderOf p : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hz, zpow_mod_orderOf]

/-- Commuting transitive permutations have rectangular coordinates with a twist
    on the vertical seam. -/
private theorem rectangular_coordinates {a : ℕ} (r u : Equiv.Perm (Fin a))
    (hr : Commute r u) (ht : IsTransitivePair r u) (t0 : Fin a) :
    Nonempty (PairGrid t0 (r, u)) := by
  classical
  have htrans : ∀ t : Fin a, ∃ i j : ℕ, (r ^ i * u ^ j) t0 = t := by
    intro t
    obtain ⟨x, y, hxy⟩ := ht t0 t
    obtain ⟨i, hi⟩ := exists_nat_power r x
    obtain ⟨j, hj⟩ := exists_nat_power u y
    exact ⟨i, j, by rw [hi, hj, hxy]⟩
  have eval_inj : ∀ i j i' j' : ℕ,
      (r ^ i * u ^ j) t0 = (r ^ i' * u ^ j') t0 →
      r ^ i * u ^ j = r ^ i' * u ^ j' := by
    intro i j i' j' heq
    have hc (b c m n : ℕ) : Commute (r ^ b * u ^ c) (r ^ m * u ^ n) :=
      ((Commute.pow_pow_self r b m).mul_right (hr.pow_pow b n)).mul_left
        ((hr.symm.pow_pow c m).mul_right (Commute.pow_pow_self u c n))
    apply Equiv.ext
    intro t
    obtain ⟨m, n, hmn⟩ := htrans t
    rw [← hmn]
    change ((r ^ i * u ^ j) * (r ^ m * u ^ n)) t0 =
      ((r ^ i' * u ^ j') * (r ^ m * u ^ n)) t0
    rw [(hc i j m n).eq, (hc i' j' m n).eq]
    change (r ^ m * u ^ n) ((r ^ i * u ^ j) t0) =
      (r ^ m * u ^ n) ((r ^ i' * u ^ j') t0)
    rw [heq]
  let d := orderOf r
  have hd : 0 < d := orderOf_pos r
  have h_exists : ∃ h : ℕ, 0 < h ∧ ∃ k : ℕ, u ^ h = r ^ k :=
    ⟨orderOf u, orderOf_pos u, 0, by rw [pow_orderOf_eq_one, pow_zero]⟩
  let h := Nat.find h_exists
  have hh : 0 < h := (Nat.find_spec h_exists).1
  obtain ⟨K, hK⟩ := (Nat.find_spec h_exists).2
  let k : Fin d := ⟨K % d, Nat.mod_lt _ hd⟩
  have hk : u ^ h = r ^ k.val := by
    change u ^ h = r ^ (K % orderOf r)
    rw [pow_mod_orderOf, ← hK]
  have hleast (n : ℕ) (hn : 0 < n) (he : ∃ k : ℕ, u ^ n = r ^ k) : h ≤ n :=
    Nat.find_min' h_exists ⟨hn, he⟩
  let f : Fin h × Fin d → Fin a := fun x => (r ^ x.2.val * u ^ x.1.val) t0
  have hinj : Function.Injective f := by
    have jle (i i' : Fin d) (j j' : Fin h)
        (he : r ^ i.val * u ^ j.val = r ^ i'.val * u ^ j'.val) :
        j'.val ≤ j.val := by
      by_contra hn
      have hj : j.val < j'.val := by omega
      have hjdiff : j'.val - j.val + j.val = j'.val :=
        Nat.sub_add_cancel (Nat.le_of_lt hj)
      have he' : r ^ i.val = r ^ i'.val * u ^ (j'.val - j.val) := by
        apply mul_right_cancel (b := u ^ j.val)
        rw [mul_assoc, ← pow_add, hjdiff]
        exact he
      have hsub : d - i'.val + i'.val = d :=
        Nat.sub_add_cancel (Nat.le_of_lt i'.isLt)
      have he'' := congrArg (fun q : Equiv.Perm (Fin a) => r ^ (d - i'.val) * q) he'
      change r ^ (d - i'.val) * r ^ i.val =
        r ^ (d - i'.val) * (r ^ i'.val * u ^ (j'.val - j.val)) at he''
      rw [← pow_add, ← mul_assoc, ← pow_add, hsub] at he''
      change r ^ (d - i'.val + i.val) = r ^ orderOf r * u ^ (j'.val - j.val) at he''
      rw [pow_orderOf_eq_one, one_mul] at he''
      have hbad := hleast (j'.val - j.val) (by omega) ⟨_, he''.symm⟩
      have hjbound := j'.isLt
      omega
    rintro ⟨j, i⟩ ⟨j', i'⟩ he
    have he' := eval_inj i.val j.val i'.val j'.val he
    have hj : j = j' := Fin.ext (le_antisymm (jle i' i j' j he'.symm) (jle i i' j j' he'))
    subst j'
    have hi : r ^ i.val = r ^ i'.val := mul_right_cancel he'
    have hmod := pow_inj_mod.mp hi
    have hmodi : i.val % d = i.val := Nat.mod_eq_of_lt i.isLt
    have hmodi' : i'.val % d = i'.val := Nat.mod_eq_of_lt i'.isLt
    change i.val % d = i'.val % d at hmod
    rw [hmodi, hmodi'] at hmod
    have hi' : i = i' := Fin.ext hmod
    subst i'
    rfl
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨i, j, hij⟩ := htrans t
    refine ⟨(⟨j % h, Nat.mod_lt _ hh⟩,
      ⟨(i + k.val * (j / h)) % d, Nat.mod_lt _ hd⟩), ?_⟩
    have hu : u ^ j = r ^ (k.val * (j / h)) * u ^ (j % h) := by
      calc
        u ^ j = u ^ (h * (j / h) + j % h) := by
          congr 1
          exact (Nat.div_add_mod j h).symm
        _ = (u ^ h) ^ (j / h) * u ^ (j % h) := by rw [pow_add, pow_mul]
        _ = _ := by rw [hk, ← pow_mul]
    change (r ^ ((i + k.val * (j / h)) % orderOf r) * u ^ (j % h)) t0 = t
    rw [pow_mod_orderOf, pow_add, mul_assoc, ← hu, hij]
  let e : Fin h × Fin d ≃ Fin a := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ x, e x = f x := fun _ => rfl
  refine ⟨⟨h, d, hh, hd, k, e, ?_, ?_, ?_, ?_⟩⟩
  · simpa using Fintype.card_congr e
  · rw [he]
    simp [f]
  · intro j i
    rw [he, he]
    change (r * (r ^ i.val * u ^ j.val)) t0 =
      (r ^ ((i.val + 1) % orderOf r) * u ^ j.val) t0
    rw [pow_mod_orderOf, pow_succ', mul_assoc]
  · intro j i
    split_ifs with hj
    · rw [he, he]
      change (u * (r ^ i.val * u ^ j.val)) t0 =
        (r ^ i.val * u ^ (j.val + 1)) t0
      rw [(hr.symm.pow_right i.val).left_comm, pow_succ']
    · have hj' : j.val + 1 = h := by have := j.isLt; omega
      rw [he, he]
      change (u * (r ^ i.val * u ^ j.val)) t0 =
        (r ^ ((i.val + k.val) % orderOf r) * u ^ (0 : ℕ)) t0
      rw [(hr.symm.pow_right i.val).left_comm, ← pow_succ', hj', hk,
        pow_zero, mul_one]
      exact congrArg (fun p : Equiv.Perm (Fin a) => p t0)
        ((pow_add r i.val k.val).symm.trans (pow_mod_orderOf r (i.val + k.val)).symm)

/-- A fixed enumeration of a rectangle taking its origin to the distinguished tile. -/
private def gridEnumeration {a h d : ℕ} (t0 : Fin a) (hh : 0 < h) (hd : 0 < d)
    (hm : h * d = a) : Fin h × Fin d ≃ Fin a :=
  let f := Fintype.equivOfCardEq (by simpa using hm :
    Fintype.card (Fin h × Fin d) = Fintype.card (Fin a))
  f.trans (Equiv.swap (f (⟨0, hh⟩, ⟨0, hd⟩)) t0)

private theorem gridEnumeration_origin {a h d : ℕ} (t0 : Fin a)
    (hh : 0 < h) (hd : 0 < d) (hm : h * d = a) :
    gridEnumeration t0 hh hd hm (⟨0, hh⟩, ⟨0, hd⟩) = t0 := by
  simp [gridEnumeration, Equiv.swap_apply_left]

private theorem grid_width_le {a h d : ℕ} (hh : 0 < h) (hm : h * d = a) : d ≤ a := by
  calc
    d = 1 * d := by simp
    _ ≤ h * d := Nat.mul_le_mul_right d hh
    _ = a := hm

/-- The width and the shifted enumeration encode the two permutations. -/
private def gridCode {a : ℕ} {t0 : Fin a} {p : Equiv.Perm (Fin a) × Equiv.Perm (Fin a)}
    (g : PairGrid t0 p) : Fin a × Equiv.Perm (Fin a) :=
  let hdle := grid_width_le g.hh g.hm
  (⟨g.d - 1, by have := g.hd; omega⟩,
    ((gridEnumeration t0 g.hh g.hd g.hm).symm.trans g.e).trans
      (Equiv.swap t0 ⟨g.k.val, lt_of_lt_of_le g.k.isLt hdle⟩))

private theorem gridCode_recovers_pair {a : ℕ} {t0 : Fin a}
    {p q : Equiv.Perm (Fin a) × Equiv.Perm (Fin a)}
    (g : PairGrid t0 p) (g' : PairGrid t0 q) (hc : gridCode g = gridCode g') : p = q := by
  obtain ⟨h, d, hh, hd, k, e, hm, hz, hr, hu⟩ := g
  obtain ⟨h', d', hh', hd', k', e', hm', hz', hr', hu'⟩ := g'
  have hwidth := congrArg (fun v : Fin a × Equiv.Perm (Fin a) => v.1.val) hc
  change d - 1 = d' - 1 at hwidth
  have dd : d = d' := by omega
  subst d'
  have hheight : h = h' := mul_right_cancel₀ (Nat.ne_of_gt hd) (hm.trans hm'.symm)
  subst h'
  let f := gridEnumeration t0 hh hd hm
  let s : Fin a := ⟨k.val, lt_of_lt_of_le k.isLt (grid_width_le hh hm)⟩
  let s' : Fin a := ⟨k'.val, lt_of_lt_of_le k'.isLt (grid_width_le hh hm)⟩
  have hcperm := congrArg Prod.snd hc
  change (f.symm.trans e).trans (Equiv.swap t0 s) =
    (f.symm.trans e').trans (Equiv.swap t0 s') at hcperm
  have hf : f.symm t0 = (⟨0, hh⟩, ⟨0, hd⟩) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    exact (gridEnumeration_origin t0 hh hd hm).symm
  have hshift := congrArg (fun π : Equiv.Perm (Fin a) => π t0) hcperm
  change Equiv.swap t0 s (e (f.symm t0)) =
    Equiv.swap t0 s' (e' (f.symm t0)) at hshift
  rw [hf, hz, hz', Equiv.swap_apply_left, Equiv.swap_apply_left] at hshift
  have hk : k = k' := by
    apply Fin.ext
    exact congrArg (fun x : Fin a => x.val) hshift
  subst k'
  have he : e = e' := by
    apply Equiv.ext
    intro x
    have hp := congrArg (fun π : Equiv.Perm (Fin a) => π (f x)) hcperm
    change Equiv.swap t0 s (e (f.symm (f x))) =
      Equiv.swap t0 s' (e' (f.symm (f x))) at hp
    rw [Equiv.symm_apply_apply] at hp
    exact (Equiv.swap t0 s).injective hp
  subst e'
  apply Prod.ext
  · ext t
    obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective t
    rw [hr, hr']
  · ext t
    obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective t
    rw [hu, hu']

/-- The number of commuting transitive pairs divided by the factorial of the size is at most the size. -/
theorem witnessWeight_le (a : ℕ) (ha : 1 ≤ a) : witnessWeight a ≤ a := by
  classical
  let t0 : Fin a := ⟨0, ha⟩
  let P := {p : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) //
    Commute p.1 p.2 ∧ IsTransitivePair p.1 p.2}
  let g (p : P) : PairGrid t0 p.val := Classical.choice
    (rectangular_coordinates p.val.1 p.val.2 p.property.1 p.property.2 t0)
  have hcount := Nat.card_le_card_of_injective (fun p : P => gridCode (g p))
    (fun p q hc => Subtype.ext (gridCode_recovers_pair (g p) (g q) hc))
  have hb : transitivePairCount a ≤ a * a.factorial := by
    change Nat.card P ≤ _
    simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm] using hcount
  unfold witnessWeight
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos a)).2
  exact_mod_cast hb

end
end OpenProblems.QEDE018

theorem solution (a : ℕ) (ha : 1 ≤ a) : OpenProblems.QEDE018.witnessWeight a ≤ a :=
  OpenProblems.QEDE018.witnessWeight_le a ha
