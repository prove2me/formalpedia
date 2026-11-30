-- Prove2me | solution 1 for MOLS.existence_except_two_six
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:28:51.068106+00:00
-- url     : https://prove2.me/submissions/30ee9a75-3ded-4dbd-a318-df16e403dc24

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

section -- Construction source


namespace MOLS.Constructions

/-- Relabel rows, columns and both symbol sets along the same equivalence. -/
def ofEquiv {n : ℕ} {A : Type*} (e : Fin n ≃ A) (f : A × A → A × A)
    (hf : f.Injective)
    (hr₁ : ∀ r, (fun c => (f (r,c)).1).Injective)
    (hr₂ : ∀ r, (fun c => (f (r,c)).2).Injective)
    (hc₁ : ∀ c, (fun r => (f (r,c)).1).Injective)
    (hc₂ : ∀ c, (fun r => (f (r,c)).2).Injective) : MOLS n where
  f p := (e.symm (f (e p.1,e p.2)).1, e.symm (f (e p.1,e p.2)).2)
  f_inj := (e.symm.prodCongr e.symm).injective.comp (hf.comp (e.prodCongr e).injective)
  r₁_inj r := e.symm.injective.comp ((hr₁ (e r)).comp e.injective)
  r₂_inj r := e.symm.injective.comp ((hr₂ (e r)).comp e.injective)
  c₁_inj c := e.symm.injective.comp ((hc₁ (e c)).comp e.injective)
  c₂_inj c := e.symm.injective.comp ((hc₂ (e c)).comp e.injective)

def empty : MOLS 0 where
  f := id
  f_inj := fun _ _ h => h
  r₁_inj r := r.elim0
  r₂_inj r := r.elim0
  c₁_inj c := c.elim0
  c₂_inj c := c.elim0

/-- The squares `r+c` and `r+a*c` are orthogonal when both slopes and their
difference are invertible. The other slope is one. -/
def linear {n : ℕ} {R : Type*} [CommRing R] (e : Fin n ≃ R) (a : R)
    (ha : IsUnit a) (hd : IsUnit (a - 1)) : MOLS n :=
  ofEquiv e (fun p => (p.1 + p.2,p.1 + a*p.2))
    (by
      intro p q h
      have h₁ : p.1+p.2 = q.1+q.2 := congrArg Prod.fst h
      have h₂ : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd h
      have hc : (a-1)*p.2 = (a-1)*q.2 := by linear_combination h₂ - h₁
      have hc' := hd.mul_right_inj.mp hc
      exact Prod.ext (by rw [hc'] at h₁; exact add_right_cancel h₁) hc')
    (fun _ _ _ h => add_left_cancel h)
    (fun _ _ _ h => ha.mul_right_inj.mp (add_left_cancel h))
    (fun _ _ _ h => add_right_cancel h)
    (fun _ _ _ h => add_right_cancel h)

noncomputable def oddOrder (n : ℕ) (hn : ¬ 2 ∣ n) : MOLS n := by
  letI : NeZero n := ⟨fun h => hn (h ▸ dvd_zero 2)⟩
  let e : Fin n ≃ ZMod n := Fintype.equivOfCardEq (by rw [Fintype.card_fin,ZMod.card])
  have hu : IsUnit (2 : ZMod n) := by
    exact (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hn)
  have hd : IsUnit ((2 : ZMod n)-1) := by
    rw [show (2 : ZMod n)-1 = 1 by ring]
    exact isUnit_one
  exact linear e 2 hu hd

/-- A finite field of order greater than two supplies the two distinct
nonzero slopes required by the linear construction. -/
noncomputable def primePower (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (h : 2 < p^r) :
    MOLS (p^r) := by
  classical
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  have hs : Fintype.card F = p^r := (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p r hr)
  let e : Fin (p^r) ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hs])
  have he : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    by_contra! hn
    have ht : (Finset.univ : Finset F) ⊆ {0,1} := by
      intro a _
      by_cases ha : a = 0
      · simp [ha]
      · simp [hn a ha]
    have hl := Finset.card_le_card ht
    rw [Finset.card_univ,hs,Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)] at hl
    omega
  let a := Classical.choose he
  obtain ⟨ha, hd⟩ := Classical.choose_spec he
  exact linear e a (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hd))

/-- The direct product of two pairs of orthogonal squares, using a
coordinatewise product alphabet. -/
def product {m n : ℕ} (A : MOLS m) (B : MOLS n) : MOLS (m*n) :=
  ofEquiv (finProdFinEquiv (m := m) (n := n)).symm
    (fun p =>
      let a := A.f (p.1.1,p.2.1)
      let b := B.f (p.1.2,p.2.2)
      ((a.1,b.1),(a.2,b.2)))
    (by
      intro p q h
      have hA : (p.1.1,p.2.1) = (q.1.1,q.2.1) := by
        apply A.f_inj
        exact Prod.ext (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.1.1) h)
          (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.2.1) h)
      have hB : (p.1.2,p.2.2) = (q.1.2,q.2.2) := by
        apply B.f_inj
        exact Prod.ext (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.1.2) h)
          (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.2.2) h)
      apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Fin m × Fin m => z.1) hA)
          (congrArg (fun z : Fin n × Fin n => z.1) hB)
      · exact Prod.ext (congrArg (fun z : Fin m × Fin m => z.2) hA)
          (congrArg (fun z : Fin n × Fin n => z.2) hB))
    (by
      intro r p q h
      apply Prod.ext
      · apply A.r₁_inj r.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.r₁_inj r.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro r p q h
      apply Prod.ext
      · apply A.r₂_inj r.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.r₂_inj r.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro c p q h
      apply Prod.ext
      · apply A.c₁_inj c.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.c₁_inj c.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro c p q h
      apply Prod.ext
      · apply A.c₂_inj c.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.c₂_inj c.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)

theorem order_of_four_dvd (n : ℕ) (h : 4 ∣ n) : Nonempty (MOLS n) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨empty⟩
  let r := n.factorization 2
  let q := ordCompl[2] n
  have hr : 2 ≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (by simpa using h)
  have hh : 2 < (2 : ℕ)^r :=
    (show 2 < (2 : ℕ)^2 from by decide).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hq : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp := product (primePower 2 r (by omega) hh) (oddOrder q hq)
  have he : 2 ^ r * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  exact ⟨he ▸ hp⟩

/-- The uniform positive range from the classical direct product construction. -/
theorem exists_of_not_two_mod_four {n : ℕ} (h : n % 4 ≠ 2) : Nonempty (MOLS n) := by
  by_cases he : 2 ∣ n
  · apply order_of_four_dvd
    omega
  · exact ⟨oddOrder n he⟩

/-- In each of the two output alphabets, moving away from (0,0) along either
axis must give the unique other symbol. The resulting equal output pairs
contradict orthogonality. -/
theorem not_order_two : ¬ Nonempty (MOLS 2) := by
  rintro ⟨A⟩
  have uniqueOther (a b t : Fin 2) (ha : a ≠ t) (hb : b ≠ t) : a = b := by
    fin_cases a <;> fin_cases b <;> fin_cases t <;> simp_all
  have hrow₁ : (A.f (0, 1)).1 ≠ (A.f (0, 0)).1 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.r₁_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hcol₁ : (A.f (1, 0)).1 ≠ (A.f (0, 0)).1 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.c₁_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hrow₂ : (A.f (0, 1)).2 ≠ (A.f (0, 0)).2 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.r₂_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hcol₂ : (A.f (1, 0)).2 ≠ (A.f (0, 0)).2 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.c₂_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have e₁ := uniqueOther _ _ _ hrow₁ hcol₁
  have e₂ := uniqueOther _ _ _ hrow₂ hcol₂
  have e : ((0, 1) : Fin 2 × Fin 2) = (1, 0) := A.f_inj (Prod.ext e₁ e₂)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst e)

end MOLS.Constructions

end

section -- OrderTen source


namespace MOLS.Constructions

/-- Parker (1959), §2, specialized to q=7 and primitive element 3.
Generated from the cyclic quadruples. The extra-symbol block selects
the linear pair at order 3. -/
def tenTable : Fin 10 → Fin 10 → Fin 10 × Fin 10 :=
  ![
    ![(0, 0), (4, 9), (1, 7), (9, 6), (2, 8), (8, 3), (7, 5), (6, 1), (5, 2), (3, 4)],
    ![(7, 6), (1, 1), (5, 9), (2, 7), (9, 0), (3, 8), (8, 4), (0, 2), (6, 3), (4, 5)],
    ![(8, 5), (7, 0), (2, 2), (6, 9), (3, 7), (9, 1), (4, 8), (1, 3), (0, 4), (5, 6)],
    ![(5, 8), (8, 6), (7, 1), (3, 3), (0, 9), (4, 7), (9, 2), (2, 4), (1, 5), (6, 0)],
    ![(9, 3), (6, 8), (8, 0), (7, 2), (4, 4), (1, 9), (5, 7), (3, 5), (2, 6), (0, 1)],
    ![(6, 7), (9, 4), (0, 8), (8, 1), (7, 3), (5, 5), (2, 9), (4, 6), (3, 0), (1, 2)],
    ![(3, 9), (0, 7), (9, 5), (1, 8), (8, 2), (7, 4), (6, 6), (5, 0), (4, 1), (2, 3)],
    ![(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (0, 6), (1, 0), (7, 7), (8, 9), (9, 8)],
    ![(4, 2), (5, 3), (6, 4), (0, 5), (1, 6), (2, 0), (3, 1), (8, 8), (9, 7), (7, 9)],
    ![(1, 4), (2, 5), (3, 6), (4, 0), (5, 1), (6, 2), (0, 3), (9, 9), (7, 8), (8, 7)]
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def orderTen : MOLS 10 where
  f p := tenTable p.1 p.2
  f_inj := by
    change ∀ p q : Fin 10 × Fin 10, tenTable p.1 p.2 = tenTable q.1 q.2 → p = q
    decide
  r₁_inj := by
    change ∀ r c d : Fin 10, (tenTable r c).1 = (tenTable r d).1 → c = d
    decide
  r₂_inj := by
    change ∀ r c d : Fin 10, (tenTable r c).2 = (tenTable r d).2 → c = d
    decide
  c₁_inj := by
    change ∀ r c d : Fin 10, (tenTable c r).1 = (tenTable d r).1 → c = d
    decide
  c₂_inj := by
    change ∀ r c d : Fin 10, (tenTable c r).2 = (tenTable d r).2 → c = d
    decide

theorem exists_order_ten : Nonempty (MOLS 10) := ⟨orderTen⟩

end MOLS.Constructions

end

section -- PairArray source


namespace MOLS.PairArrays

def columns {I A K : Type*} (row : I → K → A) (i j : K) (r : I) : A × A :=
  (row r i, row r j)

/-- Every ordered pair of entries occurs once in every pair of distinct columns. -/
def CoversPairs {I A K : Type*} (row : I → K → A) : Prop :=
  ∀ i j, i ≠ j → (columns row i j).Bijective

noncomputable def toMOLS {n : ℕ} {I A : Type*} (e : Fin n ≃ A)
    {row : I → Fin 4 → A} (h : CoversPairs row) : MOLS n := by
  let coordinate : I ≃ A × A := Equiv.ofBijective (columns row 0 1) (h 0 1 (by decide))
  let locate := coordinate.symm
  have input (p : A × A) : columns row 0 1 (locate p) = p := by
    change coordinate (coordinate.symm p) = p
    exact Equiv.apply_symm_apply coordinate p
  have input0 (p : A × A) : row (locate p) 0 = p.1 := congrArg Prod.fst (input p)
  have input1 (p : A × A) : row (locate p) 1 = p.2 := congrArg Prod.snd (input p)
  refine Constructions.ofEquiv e (fun p => columns row 2 3 (locate p)) ?_ ?_ ?_ ?_ ?_
  · exact (h 2 3 (by decide)).1.comp locate.injective
  · intro r a b hEq
    have hr : locate (r,a) = locate (r,b) :=
      (h 0 2 (by decide)).1 (Prod.ext ((input0 (r,a)).trans (input0 (r,b)).symm) hEq)
    exact congrArg Prod.snd (locate.injective hr)
  · intro r a b hEq
    have hr : locate (r,a) = locate (r,b) :=
      (h 0 3 (by decide)).1 (Prod.ext ((input0 (r,a)).trans (input0 (r,b)).symm) hEq)
    exact congrArg Prod.snd (locate.injective hr)
  · intro c a b hEq
    have hr : locate (a,c) = locate (b,c) :=
      (h 1 2 (by decide)).1 (Prod.ext ((input1 (a,c)).trans (input1 (b,c)).symm) hEq)
    exact congrArg Prod.fst (locate.injective hr)
  · intro c a b hEq
    have hr : locate (a,c) = locate (b,c) :=
      (h 1 3 (by decide)).1 (Prod.ext ((input1 (a,c)).trans (input1 (b,c)).symm) hEq)
    exact congrArg Prod.fst (locate.injective hr)

end MOLS.PairArrays

end

section -- GroupPatch source


namespace MOLS.PairArrays

abbrev GroupPoint {A G : Type*} (group : A → G) (g : G) := {x : A // group x = g}
abbrev OffDiagonal (A : Type*) := {p : A × A // p.1 ≠ p.2}

abbrev PatchIndex {A G B : Type*} (group : A → G) (block : B → Set A) :=
  (Σ g : G, GroupPoint group g × GroupPoint group g) ⊕
    (Σ b : B, OffDiagonal (block b))

def patchedRows {A G B : Type*} (group : A → G) (block : B → Set A)
    (groupRows : ∀ g, GroupPoint group g × GroupPoint group g → Fin 4 → GroupPoint group g)
    (blockRows : ∀ b, block b × block b → Fin 4 → block b) :
    PatchIndex group block → Fin 4 → A
  | .inl ⟨g,r⟩, c => (groupRows g r c).val
  | .inr ⟨b,r⟩, c => (blockRows b r.val c).val

theorem block_pair_separated {A G : Type*} {group : A → G} {block : Set A}
    {row : block × block → Fin 4 → block} (pairs : CoversPairs row)
    (diagonal : ∀ x i, row (x,x) i = x)
    (transversal : ∀ x y : block, group x.val = group y.val → x = y)
    (r : OffDiagonal block) {i j : Fin 4} (hij : i ≠ j) :
    group (row r.val i).val ≠ group (row r.val j).val := by
  intro eq
  have h := transversal _ _ eq
  have eq' : columns row i j r.val = columns row i j (row r.val i,row r.val i) := by
    apply Prod.ext
    · exact (diagonal _ _).symm
    · exact h.symm.trans (diagonal _ _).symm
  have rfl' := (pairs i j hij).1 eq'
  exact r.property ((congrArg Prod.fst rfl').trans (congrArg Prod.snd rfl').symm)

/-- Fill groups with arrays and cross-group pairs with idempotent block arrays.
Each block contains at most one point from a group. Each pair from two different
groups lies in a unique block. -/
theorem patchedRows_covers {A G B : Type*} (group : A → G) (block : B → Set A)
    (groupRows : ∀ g, GroupPoint group g × GroupPoint group g → Fin 4 → GroupPoint group g)
    (blockRows : ∀ b, block b × block b → Fin 4 → block b)
    (groupsCover : ∀ g, CoversPairs (groupRows g))
    (blocksCover : ∀ b, CoversPairs (blockRows b))
    (diagonal : ∀ b x i, blockRows b (x,x) i = x)
    (transversal : ∀ b (x y : block b), group x.val = group y.val → x = y)
    (uniqueBlock : ∀ x y, group x ≠ group y → ∃! b, x ∈ block b ∧ y ∈ block b) :
    CoversPairs (patchedRows group block groupRows blockRows) := by
  intro i j hij
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨a,b⟩
  by_cases same : group a = group b
  · let g := group a
    let target : GroupPoint group g × GroupPoint group g := ⟨⟨a,rfl⟩,⟨b,same.symm⟩⟩
    obtain ⟨r,hr⟩ := (groupsCover g i j hij).2 target
    refine ⟨Sum.inl ⟨g,r⟩,?_,?_⟩
    · exact congrArg (fun p : GroupPoint group g × GroupPoint group g => (p.1.val,p.2.val)) hr
    · rintro (⟨g',r'⟩|⟨b',r'⟩) he
      · have e0 : (groupRows g' r' i).val = a := congrArg Prod.fst he
        have eg : g' = g := (groupRows g' r' i).property.symm.trans (congrArg group e0)
        subst g'
        have hr' : columns (groupRows g) i j r' = target :=
          Prod.ext (Subtype.ext e0) (Subtype.ext (congrArg Prod.snd he))
        have sameRow : r' = r := (groupsCover g i j hij).1 (hr'.trans hr.symm)
        rw [sameRow]
      · have e0 : (blockRows b' r'.val i).val = a := congrArg Prod.fst he
        have e1 : (blockRows b' r'.val j).val = b := congrArg Prod.snd he
        exact (block_pair_separated (blocksCover b') (diagonal b') (transversal b') r' hij
          ((congrArg group e0).trans (same.trans (congrArg group e1).symm))).elim
  · obtain ⟨k,⟨ha,hb⟩,unique⟩ := uniqueBlock a b same
    let target : block k × block k := ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨r,hr⟩ := (blocksCover k i j hij).2 target
    have od : r.1 ≠ r.2 := by
      intro eq
      have eq' : a = b :=
        (congrArg (fun p => p.1.val) hr).symm.trans (by
          calc
            (blockRows k r i).val = (blockRows k r j).val := by
              cases r with
              | mk x y =>
                change x = y at eq
                subst y
                rw [diagonal k x i, diagonal k x j]
            _ = b := congrArg (fun p => p.2.val) hr)
      exact same (congrArg group eq')
    refine ⟨Sum.inr ⟨k,⟨r,od⟩⟩,?_,?_⟩
    · exact congrArg (fun p : block k × block k => (p.1.val,p.2.val)) hr
    · rintro (⟨g',r'⟩|⟨k',r'⟩) he
      · have e0 : (groupRows g' r' i).val = a := congrArg Prod.fst he
        have e1 : (groupRows g' r' j).val = b := congrArg Prod.snd he
        exact (same ((congrArg group e0).symm.trans ((groupRows g' r' i).property.trans
          ((groupRows g' r' j).property.symm.trans (congrArg group e1))))).elim
      · have e0 : (blockRows k' r'.val i).val = a := congrArg Prod.fst he
        have e1 : (blockRows k' r'.val j).val = b := congrArg Prod.snd he
        have ek : k' = k := unique k' ⟨e0 ▸ (blockRows k' r'.val i).property,
                                      e1 ▸ (blockRows k' r'.val j).property⟩
        subst k'
        have hr' : columns (blockRows k) i j r'.val = target :=
          Prod.ext (Subtype.ext e0) (Subtype.ext e1)
        have eq := (blocksCover k i j hij).1 (hr'.trans hr.symm)
        have sameRow : r' = (⟨r,od⟩ : OffDiagonal (block k)) := Subtype.ext eq
        rw [sameRow]

end MOLS.PairArrays

end

section -- TruncatedTD source


namespace MOLS.PairArrays.Truncated

abbrev Point {A : Type*} (kept : Set A) := (Fin 4 × A) ⊕ kept

def group {A : Type*} {kept : Set A} : Point kept → Fin 5
  | .inl p => p.1.castSucc
  | .inr _ => Fin.last 4

def symbol {A : Type*} {kept : Set A} : Point kept → A
  | .inl p => p.2
  | .inr p => p.val

theorem points_eq {A : Type*} {kept : Set A} {p q : Point kept}
    (hg : group p = group q) (ha : symbol p = symbol q) : p = q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have he : p.1 = q.1 := Fin.ext (congrArg (fun i : Fin 5 => i.val) hg)
      exact congrArg Sum.inl (Prod.ext he ha)
    | inr q =>
      have he : p.1.val = 4 := congrArg Fin.val hg
      omega
  | inr p =>
    cases q with
    | inl q =>
      have he : 4 = q.1.val := congrArg Fin.val hg
      omega
    | inr q =>
      exact congrArg Sum.inr (Subtype.ext ha)

def block {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I) :
    Set (Point kept) :=
  {p | symbol p = row r (group p)}

theorem block_group_injective {I A : Type*} (row : I → Fin 5 → A) (kept : Set A)
    (r : I) (p q : block row kept r) (h : group p.val = group q.val) : p = q := by
  apply Subtype.ext
  exact points_eq h (p.property.trans ((congrArg (row r) h).trans q.property.symm))

theorem pair_has_unique_block {I A : Type*} {row : I → Fin 5 → A} (h : CoversPairs row)
    (kept : Set A) (p q : Point kept) (separate : group p ≠ group q) :
    ∃! r, p ∈ block row kept r ∧ q ∈ block row kept r := by
  obtain ⟨r,hr,unique⟩ := (h (group p) (group q) separate).existsUnique (symbol p,symbol q)
  refine ⟨r,⟨(congrArg Prod.fst hr).symm,(congrArg Prod.snd hr).symm⟩,?_⟩
  intro s hs
  exact unique s (Prod.ext hs.1.symm hs.2.symm)

/-- A five-column transversal array, truncated in its fifth group.
Four full groups and the surviving part of the fifth group are filled independently. -/
noncomputable def construct {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (h : CoversPairs row)
    (groups : ∀ g, GroupPoint (@group A kept) g × GroupPoint (@group A kept) g →
      Fin 4 → GroupPoint (@group A kept) g)
    (blocks : ∀ b, block row kept b × block row kept b → Fin 4 → block row kept b)
    (groupPairs : ∀ g, CoversPairs (groups g))
    (blockPairs : ∀ b, CoversPairs (blocks b))
    (diagonal : ∀ b y j, blocks b (y,y) j = y) :
    MOLS (4*m+x) := by
  let equivalence : Fin (4*m+x) ≃ Point kept :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr
      (finProdFinEquiv.symm.trans ((Equiv.refl (Fin 4)).prodCongr e)) ex)
  apply toMOLS equivalence
  exact patchedRows_covers group (block row kept) groups blocks groupPairs blockPairs diagonal
    (block_group_injective row kept) (pair_has_unique_block h kept)

end MOLS.PairArrays.Truncated

end

section -- PatchFill source


namespace MOLS.PairArrays

def relabel {A B K : Type*} (e : A ≃ B) (rows : A × A → K → A) (p : B × B) (j : K) : B :=
  e (rows (e.symm p.1,e.symm p.2) j)

theorem relabel_covers {A B K : Type*} (e : A ≃ B) {rows : A × A → K → A}
    (h : CoversPairs rows) : CoversPairs (relabel e rows) := by
  intro i j hij
  exact (e.prodCongr e).bijective.comp ((h i j hij).comp (e.symm.prodCongr e.symm).bijective)

theorem relabel_diag {A B K : Type*} (e : A ≃ B) {rows : A × A → K → A}
    (d : ∀ x j, rows (x,x) j = x) (x : B) (j : K) :
    relabel e rows (x,x) j = x := by
  simp [relabel,d]

def molsRows {n : ℕ} (s : MOLS n) (p : Fin n × Fin n) : Fin 4 → Fin n :=
  ![p.1,p.2,(s.f p).1,(s.f p).2]

theorem swap_injective {I A K : Type*} {rows : I → K → A} {i j : K}
    (h : (columns rows i j).Injective) : (columns rows j i).Injective := by
  intro p q eq
  exact h (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))

theorem molsRows_covers {n : ℕ} (s : MOLS n) : CoversPairs (molsRows s) := by
  have h01 : (columns (molsRows s) 0 1).Injective := fun _ _ he => he
  have h02 : (columns (molsRows s) 0 2).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    exact Prod.ext rfl (s.r₁_inj r (congrArg Prod.snd h))
  have h03 : (columns (molsRows s) 0 3).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    have eq := congrArg (fun p : Fin n × Fin n => p.2) h
    exact Prod.ext rfl (s.r₂_inj r eq)
  have h12 : (columns (molsRows s) 1 2).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hc : c = c' := congrArg Prod.fst h
    subst c'
    exact Prod.ext (s.c₁_inj c (congrArg Prod.snd h)) rfl
  have h13 : (columns (molsRows s) 1 3).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hc : c = c' := congrArg Prod.fst h
    subst c'
    have eq := congrArg (fun p : Fin n × Fin n => p.2) h
    exact Prod.ext (s.c₂_inj c eq) rfl
  have h23 : (columns (molsRows s) 2 3).Injective := s.f_inj
  intro i j hne
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h03 | exact h12 |
      exact h13 | exact h23 | exact swap_injective h01 | exact swap_injective h02 |
      exact swap_injective h03 | exact swap_injective h12 | exact swap_injective h13 |
      exact swap_injective h23

def xor4 (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def alpha4 : Fin 4 → Fin 4 := ![0,2,3,1]
def beta4 : Fin 4 → Fin 4 := ![0,3,1,2]

def idempotentFour (p : Fin 4 × Fin 4) : Fin 4 → Fin 4 :=
  ![p.1,p.2, xor4 (alpha4 p.1) (beta4 p.2), xor4 (beta4 p.1) (alpha4 p.2)]

def idempotentFive (p : Fin 5 × Fin 5) : Fin 4 → Fin 5 :=
  ![p.1,p.2, 2*p.1+4*p.2, 3*p.1+3*p.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem idempotentFour_covers : CoversPairs idempotentFour := by
  have check : ∀ (i j : Fin 4), i ≠ j → ∀ p q : Fin 4 × Fin 4,
      columns idempotentFour i j p = columns idempotentFour i j q → p=q := by decide +kernel
  intro i j h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨check i j h,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem idempotentFive_covers : CoversPairs idempotentFive := by
  have check : ∀ (i j : Fin 4), i ≠ j → ∀ p q : Fin 5 × Fin 5,
      columns idempotentFive i j p = columns idempotentFive i j q → p=q := by decide +kernel
  intro i j h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨check i j h,rfl⟩

theorem idempotentFour_diag : ∀ x j, idempotentFour (x,x) j = x := by decide +kernel
theorem idempotentFive_diag : ∀ x j, idempotentFive (x,x) j = x := by decide +kernel

end MOLS.PairArrays

end

section -- TruncatedFill source


namespace MOLS.PairArrays.Truncated

def firstGroup {A : Type*} (kept : Set A) (i : Fin 4) :
    A ≃ GroupPoint (@group A kept) i.castSucc where
  toFun a := ⟨Sum.inl (i,a),rfl⟩
  invFun p := symbol p.val
  left_inv _ := rfl
  right_inv p := Subtype.ext (points_eq p.property.symm rfl)

noncomputable def lastGroup {A : Type*} (kept : Set A) :
    kept ≃ GroupPoint (@group A kept) (Fin.last 4) := by
  let f (a : kept) : GroupPoint (@group A kept) (Fin.last 4) := ⟨Sum.inr a,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Sum.inr.inj (congrArg (fun a : GroupPoint (@group A kept) (Fin.last 4) => a.val) h)
  · rintro ⟨p,hp⟩
    cases p with
    | inl p =>
      have bad : p.1.val = 4 := congrArg (fun k : Fin 5 => k.val) hp
      exact (Nat.ne_of_lt p.1.isLt bad).elim
    | inr p => exact ⟨p,rfl⟩

def prefixBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I) (j : Fin 4) :
    block row kept r := ⟨Sum.inl (j,row r j.castSucc),rfl⟩

noncomputable def shortBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I)
    (missing : row r (Fin.last 4) ∉ kept) : Fin 4 ≃ block row kept r := by
  apply Equiv.ofBijective (prefixBlock row kept r)
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun z : block row kept r => (group z.val).val) h)
  · rintro ⟨p,hp⟩
    cases p with
    | inl p =>
      have e : p.2 = row r p.1.castSucc := hp
      exact ⟨p.1,Subtype.ext (congrArg Sum.inl (Prod.ext rfl e.symm))⟩
    | inr p =>
      have hval : p.val = row r (Fin.last 4) := hp
      exact (missing (hval ▸ p.property)).elim

noncomputable def longBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I)
    (present : row r (Fin.last 4) ∈ kept) : Fin 5 ≃ block row kept r := by
  let f (j : Fin 5) : block row kept r :=
    if h : j.val < 4 then prefixBlock row kept r ⟨j.val,h⟩
    else ⟨Sum.inr ⟨row r (Fin.last 4),present⟩,rfl⟩
  have project (j : Fin 5) : group (f j).val = j := by
    dsimp [f]
    split
    · exact Fin.ext rfl
    · exact Fin.ext (by change 4 = j.val; have := j.isLt; omega)
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact (project a).symm.trans ((congrArg (fun p : block row kept r => group p.val) h).trans (project b))
  · intro p
    exact ⟨group p.val,block_group_injective row kept r _ p (project (group p.val))⟩

/-- The source's four full groups and one truncated group construction. -/
noncomputable def complete {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (cover : CoversPairs row)
    (full : MOLS m) (part : MOLS x) : MOLS (4*m+x) := by
  classical
  let groups (g : Fin 5) :
      {f : GroupPoint (@group A kept) g × GroupPoint (@group A kept) g → Fin 4 →
        GroupPoint (@group A kept) g // CoversPairs f} := by
    by_cases h : g.val < 4
    · let i : Fin 4 := ⟨g.val,h⟩
      have e' : i.castSucc = g := Fin.ext rfl
      rw [← e']
      let eqv := e.trans (firstGroup kept i)
      exact ⟨relabel eqv (molsRows full), relabel_covers eqv (molsRows_covers full)⟩
    · have e' : g = Fin.last 4 := Fin.ext (by change g.val = 4; have := g.isLt; omega)
      rw [e']
      let eqv := ex.trans (lastGroup kept)
      exact ⟨relabel eqv (molsRows part),relabel_covers eqv (molsRows_covers part)⟩
  let blocks (r : I) : {f : block row kept r × block row kept r → Fin 4 → block row kept r //
      CoversPairs f ∧ ∀ p j, f (p,p) j = p} := by
    by_cases present : row r (Fin.last 4) ∈ kept
    · let eqv := longBlock row kept r present
      exact ⟨relabel eqv idempotentFive,relabel_covers eqv idempotentFive_covers,
        relabel_diag eqv idempotentFive_diag⟩
    · let eqv := shortBlock row kept r present
      exact ⟨relabel eqv idempotentFour,relabel_covers eqv idempotentFour_covers,
        relabel_diag eqv idempotentFour_diag⟩
  exact construct e kept ex row cover (fun g => (groups g).val) (fun r => (blocks r).val)
    (fun g => (groups g).property) (fun r => (blocks r).property.1) (fun r => (blocks r).property.2)

theorem existence_four_mul_add {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (cover : CoversPairs row)
    (full : Nonempty (MOLS m)) (part : Nonempty (MOLS x)) :
    Nonempty (MOLS (4*m+x)) := by
  obtain ⟨fm⟩ := full
  obtain ⟨fx⟩ := part
  exact ⟨complete e kept ex row cover fm fx⟩

end MOLS.PairArrays.Truncated

end

section -- LinearTD source


namespace MOLS.PairArrays

def linearRows {R : Type*} [CommRing R] (a b : R) (p : R × R) : Fin 5 → R :=
  ![p.1,p.2,p.1+p.2,p.1+a*p.2,p.1+b*p.2]

theorem slopePairInj {R : Type*} [CommRing R] {a b : R} (h : IsUnit (b-a)) :
    (fun p : R × R => (p.1+a*p.2,p.1+b*p.2)).Injective := by
  intro p q he
  have e1 : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.fst he
  have e2 : p.1+b*p.2 = q.1+b*q.2 := congrArg Prod.snd he
  have eq : (b-a)*p.2 = (b-a)*q.2 := by linear_combination e2 - e1
  have es := h.mul_right_inj.mp eq
  rw [es] at e1
  exact Prod.ext (add_right_cancel e1) es

theorem leftSlopeInj {R : Type*} [CommRing R] {a : R} (h : IsUnit a) :
    (fun p : R × R => (p.1,p.1+a*p.2)).Injective := by
  intro p q e
  have el := congrArg Prod.fst e
  have es : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd e
  rw [el] at es
  exact Prod.ext el (h.mul_right_inj.mp (add_left_cancel es))

theorem rightSlopeInj {R : Type*} [CommRing R] (a : R) :
    (fun p : R × R => (p.2,p.1+a*p.2)).Injective := by
  intro p q e
  have es := congrArg Prod.fst e
  change p.2 = q.2 at es
  have el : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd e
  rw [es] at el
  exact Prod.ext (add_right_cancel el) es

theorem linearRows_covers {R : Type*} [CommRing R] [Fintype R] {a b : R}
    (au : IsUnit a) (bu : IsUnit b) (asu : IsUnit (a-1)) (bsu : IsUnit (b-1))
    (du : IsUnit (b-a)) : CoversPairs (linearRows a b) := by
  have h01 : (columns (linearRows a b) 0 1).Injective := fun _ _ h => h
  have h02 : (columns (linearRows a b) 0 2).Injective := by
    change (fun p : R × R => (p.1,p.1+p.2)).Injective
    simpa only [one_mul] using (leftSlopeInj (a := (1 : R)) isUnit_one)
  have h03 : (columns (linearRows a b) 0 3).Injective := leftSlopeInj au
  have h04 : (columns (linearRows a b) 0 4).Injective := leftSlopeInj bu
  have h12 : (columns (linearRows a b) 1 2).Injective := by
    change (fun p : R × R => (p.2,p.1+p.2)).Injective
    simpa only [one_mul] using (rightSlopeInj (1 : R))
  have h13 : (columns (linearRows a b) 1 3).Injective := rightSlopeInj a
  have h14 : (columns (linearRows a b) 1 4).Injective := rightSlopeInj b
  have h23 : (columns (linearRows a b) 2 3).Injective := by
    change (fun p : R × R => (p.1+p.2,p.1+a*p.2)).Injective
    simpa only [one_mul] using (slopePairInj asu)
  have h24 : (columns (linearRows a b) 2 4).Injective := by
    change (fun p : R × R => (p.1+p.2,p.1+b*p.2)).Injective
    simpa only [one_mul] using (slopePairInj bsu)
  have h34 : (columns (linearRows a b) 3 4).Injective := slopePairInj du
  intro i j hne
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h03 | exact h04 |
      exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 |
      exact swap_injective h01 | exact swap_injective h02 | exact swap_injective h03 |
      exact swap_injective h04 | exact swap_injective h12 | exact swap_injective h13 |
      exact swap_injective h14 | exact swap_injective h23 | exact swap_injective h24 |
      exact swap_injective h34

def residuePrefix {m x : ℕ} [NeZero m] (bound : x ≤ m) : Fin x ≃ {r : ZMod m // r.val < x} where
  toFun i := ⟨(i.val : ZMod m), (ZMod.val_natCast_of_lt (i.isLt.trans_le bound)).symm ▸ i.isLt⟩
  invFun z := ⟨z.val.val,z.property⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_le bound))
  right_inv z := Subtype.ext (ZMod.natCast_zmod_val z.val)

/-- Four full groups and a ten-point fifth group give a pair at order 4m+10
for every m at least ten coprime to six. -/
theorem exists_four_mul_add_ten {m : ℕ} (bm : 10 ≤ m) (coprime : Nat.Coprime 6 m) :
    Nonempty (MOLS (4*m+10)) := by
  let _ : NeZero m := ⟨by omega⟩
  have c2 : Nat.Coprime 2 m := coprime.coprime_dvd_left (by decide : 2 ∣ 6)
  have c3 : Nat.Coprime 3 m := coprime.coprime_dvd_left (by decide : 3 ∣ 6)
  have u2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr c2
  have u3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr c3
  have u21 : IsUnit ((2 : ZMod m)-1) := by
    rw [show (2 : ZMod m)-1 = 1 by ring]
    exact isUnit_one
  have u31 : IsUnit ((3 : ZMod m)-1) := by
    rw [show (3 : ZMod m)-1 = 2 by ring]
    exact u2
  have u32 : IsUnit ((3 : ZMod m)-2) := by
    rw [show (3 : ZMod m)-2 = 1 by ring]
    exact isUnit_one
  exact Truncated.existence_four_mul_add (ZMod.finEquiv m).toEquiv _ (residuePrefix bm)
    (linearRows 2 3) (linearRows_covers u2 u3 u21 u31 u32)
    ⟨Constructions.oddOrder m ((Nat.prime_two.coprime_iff_not_dvd).mp c2)⟩
    Constructions.exists_order_ten

end MOLS.PairArrays

end

section -- Intervals source


namespace MOLS.PairArrays

/-- Four full groups and one truncated group from a cyclic transversal array. -/
theorem exists_four_mul_add_of_coprime_six {m x : ℕ} (hm : 0 < m) (hx : x ≤ m)
    (coprime : Nat.Coprime 6 m) (part : Nonempty (MOLS x)) :
    Nonempty (MOLS (4*m+x)) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have c2 : Nat.Coprime 2 m := coprime.coprime_dvd_left (by decide : 2 ∣ 6)
  have c3 : Nat.Coprime 3 m := coprime.coprime_dvd_left (by decide : 3 ∣ 6)
  have u2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr c2
  have u3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr c3
  have u21 : IsUnit ((2 : ZMod m)-1) := by
    rw [show (2 : ZMod m)-1 = 1 by ring]
    exact isUnit_one
  have u31 : IsUnit ((3 : ZMod m)-1) := by
    rw [show (3 : ZMod m)-1 = 2 by ring]
    exact u2
  have u32 : IsUnit ((3 : ZMod m)-2) := by
    rw [show (3 : ZMod m)-2 = 1 by ring]
    exact isUnit_one
  exact Truncated.existence_four_mul_add (ZMod.finEquiv m).toEquiv _ (residuePrefix hx)
    (linearRows 2 3) (linearRows_covers u2 u3 u21 u31 u32)
    ⟨Constructions.oddOrder m ((Nat.prime_two.coprime_iff_not_dvd).mp c2)⟩
    part


private theorem coprime_six_of_remainder {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) :
    Nat.Coprime 6 m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> decide

theorem nearby_coprime_six (t : ℕ) (ht : 23 ≤ t) :
    ∃ m j : ℕ, t = m+j ∧ 22 ≤ m ∧ j ≤ 3 ∧ Nat.Coprime 6 m := by
  let q := t / 6
  let r := t % 6
  have dec : t = 6*q+r := by dsimp [q, r]; omega
  have hr : r < 6 := Nat.mod_lt _ (by decide)
  by_cases zero : r = 0
  · refine ⟨6*(q-1)+5,1,by omega,by omega,by decide,?_⟩
    exact coprime_six_of_remainder (.inr (by omega))
  by_cases five : r = 5
  · refine ⟨6*q+5,0,by omega,by omega,by decide,?_⟩
    exact coprime_six_of_remainder (.inr (by omega))
  refine ⟨6*q+1,r-1,by omega,by omega,by omega,?_⟩
  exact coprime_six_of_remainder (.inl (by omega))

/-- Three additional seed orders suffice for every order at least 102. -/
theorem exists_large_of_three_seeds
    (h14 : Nonempty (MOLS 14)) (h18 : Nonempty (MOLS 18)) (h22 : Nonempty (MOLS 22))
    {n : ℕ} (hn : 102 ≤ n) :
    Nonempty (MOLS n) := by
  by_cases hmod : n % 4 = 2
  · have hbase : n = 4*((n-10)/4)+10 := by omega
    obtain ⟨m,j,hm,hbound,hj,hcop⟩ := nearby_coprime_six ((n-10)/4) (by omega)
    let x := 4*j+10
    have hn' : n = 4*m+x := by dsimp [x]; omega
    have hx : x ≤ m := by dsimp [x]; omega
    have hpart : Nonempty (MOLS x) := by
      have hval : x = 10 ∨ x = 14 ∨ x = 18 ∨ x = 22 := by dsimp [x]; omega
      rcases hval with h | h | h | h
      · simpa only [h] using Constructions.exists_order_ten
      · simpa only [h] using h14
      · simpa only [h] using h18
      · simpa only [h] using h22
    rw [hn']
    exact exists_four_mul_add_of_coprime_six (by omega) hx hcop hpart
  · exact Constructions.exists_of_not_two_mod_four hmod

end MOLS.PairArrays

end

section -- TableCertificate source


namespace MOLS.PairArrays

def rowsOfList {n : ℕ} (data : List (Fin 4 → Fin n)) :
    Fin data.length → Fin 4 → Fin n :=
  fun r => data[r.val]

def pairCodes {n : ℕ} (data : List (Fin 4 → Fin n)) (i j : Fin 4) : List ℕ :=
  data.map fun r => (r i).val * n + (r j).val

-- An explicit fuel makes the computation reducible in the kernel.
def mergeCodes : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | f+1, a::as, b::bs =>
      if a ≤ b then a :: mergeCodes f as (b::bs) else b :: mergeCodes f (a::as) bs

theorem mergeCodes_perm (f : ℕ) (a b : List ℕ) :
    List.Perm (mergeCodes f a b) (a ++ b) := by
  induction f generalizing a b with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases a with
    | nil => exact List.Perm.refl _
    | cons a as =>
      cases b with
      | nil => simpa [mergeCodes] using (List.Perm.refl (a::as))
      | cons b bs =>
        by_cases test : a ≤ b
        · simpa [mergeCodes, test] using (ih as (b::bs)).cons a
        · have p := ((ih (a::as) bs).cons b).trans
            (List.perm_middle (a := b) (l₁ := a::as) (l₂ := bs)).symm
          simpa [mergeCodes, test] using p

def mergePass : List (List ℕ) → List (List ℕ)
  | a::b::rest => mergeCodes (a.length + b.length) a b :: mergePass rest
  | other => other

theorem mergePass_perm (xs : List (List ℕ)) :
    List.Perm (mergePass xs).flatten xs.flatten := by
  induction xs using mergePass.induct with
  | case1 a b rest ih =>
      simp only [mergePass, List.flatten_cons]
      exact ((mergeCodes_perm (a.length+b.length) a b).append ih).trans
        (by rw [List.append_assoc])
  | case2 xs _ =>
      rw [mergePass.eq_2 _ ‹_›]

def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, xs => xs.flatten
  | _+1, [] => []
  | _+1, [x] => x
  | f+1, a::b::xs => mergeAll f (mergePass (a::b::xs))

theorem mergeAll_perm (f : ℕ) (xs : List (List ℕ)) :
    List.Perm (mergeAll f xs) xs.flatten := by
  induction f generalizing xs with
  | zero => exact List.Perm.refl _
  | succ f ih =>
      cases xs with
      | nil => exact List.Perm.refl _
      | cons a xs =>
        cases xs with
        | nil => simpa [mergeAll] using (List.Perm.refl a)
        | cons b rest =>
          exact (ih (mergePass (a::b::rest))).trans (mergePass_perm _)

def sortedCodes {n : ℕ} (data : List (Fin 4 → Fin n)) (i j : Fin 4) : List ℕ :=
  let codes := pairCodes data i j
  mergeAll codes.length (codes.map fun n => [n])

theorem sortedCodes_perm {n : ℕ} (data : List (Fin 4 → Fin n)) (i j : Fin 4) :
    List.Perm (sortedCodes data i j) (pairCodes data i j) := by
  have flat (l : List ℕ) : (l.map (fun n => [n])).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa only [flat, sortedCodes] using
    mergeAll_perm (pairCodes data i j).length ((pairCodes data i j).map fun n => [n])

theorem columns_injective_of_sorted {n : ℕ} {data : List (Fin 4 → Fin n)} {i j : Fin 4}
    (h : sortedCodes data i j = List.range (n*n)) :
    (columns (rowsOfList data) i j).Injective := by
  have perm := sortedCodes_perm data i j
  rw [h] at perm
  have noDup := perm.nodup_iff.mp List.nodup_range
  intro a b eq
  apply Fin.ext
  have ha : a.val < (pairCodes data i j).length := by simpa [pairCodes] using a.isLt
  have hb : b.val < (pairCodes data i j).length := by simpa [pairCodes] using b.isLt
  apply (noDup.getElem_inj_iff (hi := ha) (hj := hb)).mp
  have eqCode := congrArg (fun val : Fin n × Fin n => val.1.val*n+val.2.val) eq
  simpa [pairCodes, rowsOfList, columns] using eqCode

theorem exists_of_sorted_table {n : ℕ} (data : List (Fin 4 → Fin n))
    (hcard : data.length = n*n)
    (checks : ∀ i j, i < j → sortedCodes data i j = List.range (n*n)) :
    Nonempty (MOLS n) := by
  have inj {i j : Fin 4} (hd : i ≠ j) : (columns (rowsOfList data) i j).Injective := by
    rcases lt_or_gt_of_ne hd with hij | hji
    · exact columns_injective_of_sorted (checks i j hij)
    · exact swap_injective (columns_injective_of_sorted (checks j i hji))
  have cover : CoversPairs (rowsOfList data) := by
    intro i j hd
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj hd, by simp [hcard]⟩
  exact ⟨toMOLS (Equiv.refl (Fin n)) cover⟩

end MOLS.PairArrays

end

section -- Seed14 source


namespace MOLS.PairArrays.Seeds

/-- Bose, Shrikhande and Parker (1960), Example (11), pp. 200–201. -/
def rows14 : List (Fin 4 → Fin 14) := [
  ![0, 0, 0, 0],
  ![1, 1, 1, 1],
  ![2, 2, 2, 2],
  ![3, 3, 3, 3],
  ![4, 4, 4, 4],
  ![5, 5, 5, 5],
  ![6, 6, 6, 6],
  ![7, 7, 7, 7],
  ![8, 8, 8, 8],
  ![9, 9, 9, 9],
  ![10, 10, 10, 10],
  ![0, 1, 4, 6],
  ![1, 4, 6, 0],
  ![4, 6, 0, 1],
  ![6, 0, 1, 4],
  ![11, 0, 4, 1],
  ![0, 4, 1, 11],
  ![4, 1, 11, 0],
  ![1, 11, 0, 4],
  ![12, 0, 6, 2],
  ![0, 6, 2, 12],
  ![6, 2, 12, 0],
  ![2, 12, 0, 6],
  ![13, 0, 9, 8],
  ![0, 9, 8, 13],
  ![9, 8, 13, 0],
  ![8, 13, 0, 9],
  ![1, 2, 5, 7],
  ![2, 5, 7, 1],
  ![5, 7, 1, 2],
  ![7, 1, 2, 5],
  ![11, 1, 5, 2],
  ![1, 5, 2, 11],
  ![5, 2, 11, 1],
  ![2, 11, 1, 5],
  ![12, 1, 7, 3],
  ![1, 7, 3, 12],
  ![7, 3, 12, 1],
  ![3, 12, 1, 7],
  ![13, 1, 10, 9],
  ![1, 10, 9, 13],
  ![10, 9, 13, 1],
  ![9, 13, 1, 10],
  ![2, 3, 6, 8],
  ![3, 6, 8, 2],
  ![6, 8, 2, 3],
  ![8, 2, 3, 6],
  ![11, 2, 6, 3],
  ![2, 6, 3, 11],
  ![6, 3, 11, 2],
  ![3, 11, 2, 6],
  ![12, 2, 8, 4],
  ![2, 8, 4, 12],
  ![8, 4, 12, 2],
  ![4, 12, 2, 8],
  ![13, 2, 0, 10],
  ![2, 0, 10, 13],
  ![0, 10, 13, 2],
  ![10, 13, 2, 0],
  ![3, 4, 7, 9],
  ![4, 7, 9, 3],
  ![7, 9, 3, 4],
  ![9, 3, 4, 7],
  ![11, 3, 7, 4],
  ![3, 7, 4, 11],
  ![7, 4, 11, 3],
  ![4, 11, 3, 7],
  ![12, 3, 9, 5],
  ![3, 9, 5, 12],
  ![9, 5, 12, 3],
  ![5, 12, 3, 9],
  ![13, 3, 1, 0],
  ![3, 1, 0, 13],
  ![1, 0, 13, 3],
  ![0, 13, 3, 1],
  ![4, 5, 8, 10],
  ![5, 8, 10, 4],
  ![8, 10, 4, 5],
  ![10, 4, 5, 8],
  ![11, 4, 8, 5],
  ![4, 8, 5, 11],
  ![8, 5, 11, 4],
  ![5, 11, 4, 8],
  ![12, 4, 10, 6],
  ![4, 10, 6, 12],
  ![10, 6, 12, 4],
  ![6, 12, 4, 10],
  ![13, 4, 2, 1],
  ![4, 2, 1, 13],
  ![2, 1, 13, 4],
  ![1, 13, 4, 2],
  ![5, 6, 9, 0],
  ![6, 9, 0, 5],
  ![9, 0, 5, 6],
  ![0, 5, 6, 9],
  ![11, 5, 9, 6],
  ![5, 9, 6, 11],
  ![9, 6, 11, 5],
  ![6, 11, 5, 9],
  ![12, 5, 0, 7],
  ![5, 0, 7, 12],
  ![0, 7, 12, 5],
  ![7, 12, 5, 0],
  ![13, 5, 3, 2],
  ![5, 3, 2, 13],
  ![3, 2, 13, 5],
  ![2, 13, 5, 3],
  ![6, 7, 10, 1],
  ![7, 10, 1, 6],
  ![10, 1, 6, 7],
  ![1, 6, 7, 10],
  ![11, 6, 10, 7],
  ![6, 10, 7, 11],
  ![10, 7, 11, 6],
  ![7, 11, 6, 10],
  ![12, 6, 1, 8],
  ![6, 1, 8, 12],
  ![1, 8, 12, 6],
  ![8, 12, 6, 1],
  ![13, 6, 4, 3],
  ![6, 4, 3, 13],
  ![4, 3, 13, 6],
  ![3, 13, 6, 4],
  ![7, 8, 0, 2],
  ![8, 0, 2, 7],
  ![0, 2, 7, 8],
  ![2, 7, 8, 0],
  ![11, 7, 0, 8],
  ![7, 0, 8, 11],
  ![0, 8, 11, 7],
  ![8, 11, 7, 0],
  ![12, 7, 2, 9],
  ![7, 2, 9, 12],
  ![2, 9, 12, 7],
  ![9, 12, 7, 2],
  ![13, 7, 5, 4],
  ![7, 5, 4, 13],
  ![5, 4, 13, 7],
  ![4, 13, 7, 5],
  ![8, 9, 1, 3],
  ![9, 1, 3, 8],
  ![1, 3, 8, 9],
  ![3, 8, 9, 1],
  ![11, 8, 1, 9],
  ![8, 1, 9, 11],
  ![1, 9, 11, 8],
  ![9, 11, 8, 1],
  ![12, 8, 3, 10],
  ![8, 3, 10, 12],
  ![3, 10, 12, 8],
  ![10, 12, 8, 3],
  ![13, 8, 6, 5],
  ![8, 6, 5, 13],
  ![6, 5, 13, 8],
  ![5, 13, 8, 6],
  ![9, 10, 2, 4],
  ![10, 2, 4, 9],
  ![2, 4, 9, 10],
  ![4, 9, 10, 2],
  ![11, 9, 2, 10],
  ![9, 2, 10, 11],
  ![2, 10, 11, 9],
  ![10, 11, 9, 2],
  ![12, 9, 4, 0],
  ![9, 4, 0, 12],
  ![4, 0, 12, 9],
  ![0, 12, 9, 4],
  ![13, 9, 7, 6],
  ![9, 7, 6, 13],
  ![7, 6, 13, 9],
  ![6, 13, 9, 7],
  ![10, 0, 3, 5],
  ![0, 3, 5, 10],
  ![3, 5, 10, 0],
  ![5, 10, 0, 3],
  ![11, 10, 3, 0],
  ![10, 3, 0, 11],
  ![3, 0, 11, 10],
  ![0, 11, 10, 3],
  ![12, 10, 5, 1],
  ![10, 5, 1, 12],
  ![5, 1, 12, 10],
  ![1, 12, 10, 5],
  ![13, 10, 8, 7],
  ![10, 8, 7, 13],
  ![8, 7, 13, 10],
  ![7, 13, 10, 8],
  ![11, 11, 11, 11],
  ![11, 12, 12, 13],
  ![11, 13, 13, 12],
  ![12, 11, 12, 12],
  ![12, 12, 13, 11],
  ![12, 13, 11, 13],
  ![13, 11, 13, 13],
  ![13, 12, 11, 12],
  ![13, 13, 12, 11]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem order14 : Nonempty (MOLS 14) := by
  refine exists_of_sorted_table rows14 (by rfl) ?_
  decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Seed18 source


namespace MOLS.PairArrays.Seeds

/-- Bose, Shrikhande and Parker (1960), Theorem 3 and Example (2), p. 193. -/
def rows18 : List (Fin 4 → Fin 18) := [
  ![15, 15, 15, 15],
  ![15, 16, 16, 17],
  ![15, 17, 17, 16],
  ![16, 15, 16, 16],
  ![16, 16, 17, 15],
  ![16, 17, 15, 17],
  ![17, 15, 17, 17],
  ![17, 16, 15, 16],
  ![17, 17, 16, 15],
  ![0, 4, 12, 8],
  ![0, 8, 4, 12],
  ![0, 12, 8, 4],
  ![4, 0, 8, 12],
  ![4, 8, 12, 0],
  ![4, 12, 0, 8],
  ![8, 0, 12, 4],
  ![8, 4, 0, 12],
  ![8, 12, 4, 0],
  ![12, 0, 4, 8],
  ![12, 4, 8, 0],
  ![12, 8, 0, 4],
  ![2, 6, 14, 10],
  ![2, 10, 6, 14],
  ![2, 14, 10, 6],
  ![6, 2, 10, 14],
  ![6, 10, 14, 2],
  ![6, 14, 2, 10],
  ![10, 2, 14, 6],
  ![10, 6, 2, 14],
  ![10, 14, 6, 2],
  ![14, 2, 6, 10],
  ![14, 6, 10, 2],
  ![14, 10, 2, 6],
  ![1, 5, 13, 9],
  ![1, 9, 5, 13],
  ![1, 13, 9, 5],
  ![5, 1, 9, 13],
  ![5, 9, 13, 1],
  ![5, 13, 1, 9],
  ![9, 1, 13, 5],
  ![9, 5, 1, 13],
  ![9, 13, 5, 1],
  ![13, 1, 5, 9],
  ![13, 5, 9, 1],
  ![13, 9, 1, 5],
  ![3, 4, 6, 5],
  ![3, 5, 4, 6],
  ![3, 6, 5, 4],
  ![4, 3, 5, 6],
  ![4, 5, 6, 3],
  ![4, 6, 3, 5],
  ![5, 3, 6, 4],
  ![5, 4, 3, 6],
  ![5, 6, 4, 3],
  ![6, 3, 4, 5],
  ![6, 4, 5, 3],
  ![6, 5, 3, 4],
  ![0, 3, 15, 13],
  ![0, 10, 13, 3],
  ![0, 13, 10, 15],
  ![0, 15, 3, 10],
  ![3, 0, 10, 13],
  ![3, 10, 0, 15],
  ![3, 13, 15, 10],
  ![3, 15, 13, 0],
  ![10, 0, 15, 3],
  ![10, 3, 13, 15],
  ![10, 13, 3, 0],
  ![10, 15, 0, 13],
  ![13, 0, 3, 15],
  ![13, 3, 0, 10],
  ![13, 10, 15, 0],
  ![13, 15, 10, 3],
  ![15, 0, 13, 10],
  ![15, 3, 10, 0],
  ![15, 10, 3, 13],
  ![15, 13, 0, 3],
  ![2, 3, 17, 12],
  ![2, 9, 12, 3],
  ![2, 12, 9, 17],
  ![2, 17, 3, 9],
  ![3, 2, 9, 12],
  ![3, 9, 2, 17],
  ![3, 12, 17, 9],
  ![3, 17, 12, 2],
  ![9, 2, 17, 3],
  ![9, 3, 12, 17],
  ![9, 12, 3, 2],
  ![9, 17, 2, 12],
  ![12, 2, 3, 17],
  ![12, 3, 2, 9],
  ![12, 9, 17, 2],
  ![12, 17, 9, 3],
  ![17, 2, 12, 9],
  ![17, 3, 9, 2],
  ![17, 9, 3, 12],
  ![17, 12, 2, 3],
  ![1, 3, 16, 14],
  ![1, 8, 14, 3],
  ![1, 14, 8, 16],
  ![1, 16, 3, 8],
  ![3, 1, 8, 14],
  ![3, 8, 1, 16],
  ![3, 14, 16, 8],
  ![3, 16, 14, 1],
  ![8, 1, 16, 3],
  ![8, 3, 14, 16],
  ![8, 14, 3, 1],
  ![8, 16, 1, 14],
  ![14, 1, 3, 16],
  ![14, 3, 1, 8],
  ![14, 8, 16, 1],
  ![14, 16, 8, 3],
  ![16, 1, 14, 8],
  ![16, 3, 8, 1],
  ![16, 8, 3, 14],
  ![16, 14, 1, 3],
  ![11, 12, 14, 13],
  ![11, 13, 12, 14],
  ![11, 14, 13, 12],
  ![12, 11, 13, 14],
  ![12, 13, 14, 11],
  ![12, 14, 11, 13],
  ![13, 11, 14, 12],
  ![13, 12, 11, 14],
  ![13, 14, 12, 11],
  ![14, 11, 12, 13],
  ![14, 12, 13, 11],
  ![14, 13, 11, 12],
  ![0, 6, 16, 11],
  ![0, 9, 11, 6],
  ![0, 11, 9, 16],
  ![0, 16, 6, 9],
  ![6, 0, 9, 11],
  ![6, 9, 0, 16],
  ![6, 11, 16, 9],
  ![6, 16, 11, 0],
  ![9, 0, 16, 6],
  ![9, 6, 11, 16],
  ![9, 11, 6, 0],
  ![9, 16, 0, 11],
  ![11, 0, 6, 16],
  ![11, 6, 0, 9],
  ![11, 9, 16, 0],
  ![11, 16, 9, 6],
  ![16, 0, 11, 9],
  ![16, 6, 9, 0],
  ![16, 9, 6, 11],
  ![16, 11, 0, 6],
  ![2, 5, 15, 11],
  ![2, 8, 11, 5],
  ![2, 11, 8, 15],
  ![2, 15, 5, 8],
  ![5, 2, 8, 11],
  ![5, 8, 2, 15],
  ![5, 11, 15, 8],
  ![5, 15, 11, 2],
  ![8, 2, 15, 5],
  ![8, 5, 11, 15],
  ![8, 11, 5, 2],
  ![8, 15, 2, 11],
  ![11, 2, 5, 15],
  ![11, 5, 2, 8],
  ![11, 8, 15, 2],
  ![11, 15, 8, 5],
  ![15, 2, 11, 8],
  ![15, 5, 8, 2],
  ![15, 8, 5, 11],
  ![15, 11, 2, 5],
  ![1, 4, 17, 11],
  ![1, 10, 11, 4],
  ![1, 11, 10, 17],
  ![1, 17, 4, 10],
  ![4, 1, 10, 11],
  ![4, 10, 1, 17],
  ![4, 11, 17, 10],
  ![4, 17, 11, 1],
  ![10, 1, 17, 4],
  ![10, 4, 11, 17],
  ![10, 11, 4, 1],
  ![10, 17, 1, 11],
  ![11, 1, 4, 17],
  ![11, 4, 1, 10],
  ![11, 10, 17, 1],
  ![11, 17, 10, 4],
  ![17, 1, 11, 10],
  ![17, 4, 10, 1],
  ![17, 10, 4, 11],
  ![17, 11, 1, 4],
  ![7, 8, 10, 9],
  ![7, 9, 8, 10],
  ![7, 10, 9, 8],
  ![8, 7, 9, 10],
  ![8, 9, 10, 7],
  ![8, 10, 7, 9],
  ![9, 7, 10, 8],
  ![9, 8, 7, 10],
  ![9, 10, 8, 7],
  ![10, 7, 8, 9],
  ![10, 8, 9, 7],
  ![10, 9, 7, 8],
  ![0, 5, 17, 14],
  ![0, 7, 14, 5],
  ![0, 14, 7, 17],
  ![0, 17, 5, 7],
  ![5, 0, 7, 14],
  ![5, 7, 0, 17],
  ![5, 14, 17, 7],
  ![5, 17, 14, 0],
  ![7, 0, 17, 5],
  ![7, 5, 14, 17],
  ![7, 14, 5, 0],
  ![7, 17, 0, 14],
  ![14, 0, 5, 17],
  ![14, 5, 0, 7],
  ![14, 7, 17, 0],
  ![14, 17, 7, 5],
  ![17, 0, 14, 7],
  ![17, 5, 7, 0],
  ![17, 7, 5, 14],
  ![17, 14, 0, 5],
  ![2, 4, 16, 13],
  ![2, 7, 13, 4],
  ![2, 13, 7, 16],
  ![2, 16, 4, 7],
  ![4, 2, 7, 13],
  ![4, 7, 2, 16],
  ![4, 13, 16, 7],
  ![4, 16, 13, 2],
  ![7, 2, 16, 4],
  ![7, 4, 13, 16],
  ![7, 13, 4, 2],
  ![7, 16, 2, 13],
  ![13, 2, 4, 16],
  ![13, 4, 2, 7],
  ![13, 7, 16, 2],
  ![13, 16, 7, 4],
  ![16, 2, 13, 7],
  ![16, 4, 7, 2],
  ![16, 7, 4, 13],
  ![16, 13, 2, 4],
  ![1, 6, 15, 12],
  ![1, 7, 12, 6],
  ![1, 12, 7, 15],
  ![1, 15, 6, 7],
  ![6, 1, 7, 12],
  ![6, 7, 1, 15],
  ![6, 12, 15, 7],
  ![6, 15, 12, 1],
  ![7, 1, 15, 6],
  ![7, 6, 12, 15],
  ![7, 12, 6, 1],
  ![7, 15, 1, 12],
  ![12, 1, 6, 15],
  ![12, 6, 1, 7],
  ![12, 7, 15, 1],
  ![12, 15, 7, 6],
  ![15, 1, 12, 7],
  ![15, 6, 7, 1],
  ![15, 7, 6, 12],
  ![15, 12, 1, 6],
  ![0, 0, 0, 0],
  ![0, 1, 1, 2],
  ![0, 2, 2, 1],
  ![1, 0, 1, 1],
  ![1, 1, 2, 0],
  ![1, 2, 0, 2],
  ![2, 0, 2, 2],
  ![2, 1, 0, 1],
  ![2, 2, 1, 0],
  ![4, 9, 15, 14],
  ![4, 14, 9, 15],
  ![4, 15, 14, 9],
  ![9, 4, 14, 15],
  ![9, 14, 15, 4],
  ![9, 15, 4, 14],
  ![14, 4, 15, 9],
  ![14, 9, 4, 15],
  ![14, 15, 9, 4],
  ![15, 4, 9, 14],
  ![15, 9, 14, 4],
  ![15, 14, 4, 9],
  ![6, 8, 17, 13],
  ![6, 13, 8, 17],
  ![6, 17, 13, 8],
  ![8, 6, 13, 17],
  ![8, 13, 17, 6],
  ![8, 17, 6, 13],
  ![13, 6, 17, 8],
  ![13, 8, 6, 17],
  ![13, 17, 8, 6],
  ![17, 6, 8, 13],
  ![17, 8, 13, 6],
  ![17, 13, 6, 8],
  ![5, 10, 16, 12],
  ![5, 12, 10, 16],
  ![5, 16, 12, 10],
  ![10, 5, 12, 16],
  ![10, 12, 16, 5],
  ![10, 16, 5, 12],
  ![12, 5, 16, 10],
  ![12, 10, 5, 16],
  ![12, 16, 10, 5],
  ![16, 5, 10, 12],
  ![16, 10, 12, 5],
  ![16, 12, 5, 10],
  ![3, 3, 3, 3],
  ![3, 7, 7, 11],
  ![3, 11, 11, 7],
  ![7, 3, 7, 7],
  ![7, 7, 11, 3],
  ![7, 11, 3, 11],
  ![11, 3, 11, 11],
  ![11, 7, 3, 7],
  ![11, 11, 7, 3],
  ![4, 4, 4, 4],
  ![5, 5, 5, 5],
  ![6, 6, 6, 6],
  ![8, 8, 8, 8],
  ![9, 9, 9, 9],
  ![10, 10, 10, 10],
  ![12, 12, 12, 12],
  ![13, 13, 13, 13],
  ![14, 14, 14, 14]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem order18 : Nonempty (MOLS 18) := by
  refine exists_of_sorted_table rows18 (by rfl) ?_
  decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Seed22 source


namespace MOLS.PairArrays.Seeds

/-- Bose, Shrikhande and Parker (1960), Theorem 9, p. 199, m=7. -/
def rows22 : List (Fin 4 → Fin 22) := [
  ![0, 0, 0, 0],
  ![1, 1, 1, 1],
  ![2, 2, 2, 2],
  ![3, 3, 3, 3],
  ![4, 4, 4, 4],
  ![5, 5, 5, 5],
  ![6, 6, 6, 6],
  ![7, 7, 7, 7],
  ![8, 8, 8, 8],
  ![9, 9, 9, 9],
  ![10, 10, 10, 10],
  ![11, 11, 11, 11],
  ![12, 12, 12, 12],
  ![13, 13, 13, 13],
  ![14, 14, 14, 14],
  ![0, 1, 14, 15],
  ![1, 0, 15, 14],
  ![14, 15, 0, 1],
  ![15, 14, 1, 0],
  ![0, 2, 13, 16],
  ![2, 0, 16, 13],
  ![13, 16, 0, 2],
  ![16, 13, 2, 0],
  ![0, 3, 12, 17],
  ![3, 0, 17, 12],
  ![12, 17, 0, 3],
  ![17, 12, 3, 0],
  ![0, 4, 11, 18],
  ![4, 0, 18, 11],
  ![11, 18, 0, 4],
  ![18, 11, 4, 0],
  ![0, 5, 10, 19],
  ![5, 0, 19, 10],
  ![10, 19, 0, 5],
  ![19, 10, 5, 0],
  ![0, 6, 9, 20],
  ![6, 0, 20, 9],
  ![9, 20, 0, 6],
  ![20, 9, 6, 0],
  ![0, 7, 8, 21],
  ![7, 0, 21, 8],
  ![8, 21, 0, 7],
  ![21, 8, 7, 0],
  ![1, 2, 0, 15],
  ![2, 1, 15, 0],
  ![0, 15, 1, 2],
  ![15, 0, 2, 1],
  ![1, 3, 14, 16],
  ![3, 1, 16, 14],
  ![14, 16, 1, 3],
  ![16, 14, 3, 1],
  ![1, 4, 13, 17],
  ![4, 1, 17, 13],
  ![13, 17, 1, 4],
  ![17, 13, 4, 1],
  ![1, 5, 12, 18],
  ![5, 1, 18, 12],
  ![12, 18, 1, 5],
  ![18, 12, 5, 1],
  ![1, 6, 11, 19],
  ![6, 1, 19, 11],
  ![11, 19, 1, 6],
  ![19, 11, 6, 1],
  ![1, 7, 10, 20],
  ![7, 1, 20, 10],
  ![10, 20, 1, 7],
  ![20, 10, 7, 1],
  ![1, 8, 9, 21],
  ![8, 1, 21, 9],
  ![9, 21, 1, 8],
  ![21, 9, 8, 1],
  ![2, 3, 1, 15],
  ![3, 2, 15, 1],
  ![1, 15, 2, 3],
  ![15, 1, 3, 2],
  ![2, 4, 0, 16],
  ![4, 2, 16, 0],
  ![0, 16, 2, 4],
  ![16, 0, 4, 2],
  ![2, 5, 14, 17],
  ![5, 2, 17, 14],
  ![14, 17, 2, 5],
  ![17, 14, 5, 2],
  ![2, 6, 13, 18],
  ![6, 2, 18, 13],
  ![13, 18, 2, 6],
  ![18, 13, 6, 2],
  ![2, 7, 12, 19],
  ![7, 2, 19, 12],
  ![12, 19, 2, 7],
  ![19, 12, 7, 2],
  ![2, 8, 11, 20],
  ![8, 2, 20, 11],
  ![11, 20, 2, 8],
  ![20, 11, 8, 2],
  ![2, 9, 10, 21],
  ![9, 2, 21, 10],
  ![10, 21, 2, 9],
  ![21, 10, 9, 2],
  ![3, 4, 2, 15],
  ![4, 3, 15, 2],
  ![2, 15, 3, 4],
  ![15, 2, 4, 3],
  ![3, 5, 1, 16],
  ![5, 3, 16, 1],
  ![1, 16, 3, 5],
  ![16, 1, 5, 3],
  ![3, 6, 0, 17],
  ![6, 3, 17, 0],
  ![0, 17, 3, 6],
  ![17, 0, 6, 3],
  ![3, 7, 14, 18],
  ![7, 3, 18, 14],
  ![14, 18, 3, 7],
  ![18, 14, 7, 3],
  ![3, 8, 13, 19],
  ![8, 3, 19, 13],
  ![13, 19, 3, 8],
  ![19, 13, 8, 3],
  ![3, 9, 12, 20],
  ![9, 3, 20, 12],
  ![12, 20, 3, 9],
  ![20, 12, 9, 3],
  ![3, 10, 11, 21],
  ![10, 3, 21, 11],
  ![11, 21, 3, 10],
  ![21, 11, 10, 3],
  ![4, 5, 3, 15],
  ![5, 4, 15, 3],
  ![3, 15, 4, 5],
  ![15, 3, 5, 4],
  ![4, 6, 2, 16],
  ![6, 4, 16, 2],
  ![2, 16, 4, 6],
  ![16, 2, 6, 4],
  ![4, 7, 1, 17],
  ![7, 4, 17, 1],
  ![1, 17, 4, 7],
  ![17, 1, 7, 4],
  ![4, 8, 0, 18],
  ![8, 4, 18, 0],
  ![0, 18, 4, 8],
  ![18, 0, 8, 4],
  ![4, 9, 14, 19],
  ![9, 4, 19, 14],
  ![14, 19, 4, 9],
  ![19, 14, 9, 4],
  ![4, 10, 13, 20],
  ![10, 4, 20, 13],
  ![13, 20, 4, 10],
  ![20, 13, 10, 4],
  ![4, 11, 12, 21],
  ![11, 4, 21, 12],
  ![12, 21, 4, 11],
  ![21, 12, 11, 4],
  ![5, 6, 4, 15],
  ![6, 5, 15, 4],
  ![4, 15, 5, 6],
  ![15, 4, 6, 5],
  ![5, 7, 3, 16],
  ![7, 5, 16, 3],
  ![3, 16, 5, 7],
  ![16, 3, 7, 5],
  ![5, 8, 2, 17],
  ![8, 5, 17, 2],
  ![2, 17, 5, 8],
  ![17, 2, 8, 5],
  ![5, 9, 1, 18],
  ![9, 5, 18, 1],
  ![1, 18, 5, 9],
  ![18, 1, 9, 5],
  ![5, 10, 0, 19],
  ![10, 5, 19, 0],
  ![0, 19, 5, 10],
  ![19, 0, 10, 5],
  ![5, 11, 14, 20],
  ![11, 5, 20, 14],
  ![14, 20, 5, 11],
  ![20, 14, 11, 5],
  ![5, 12, 13, 21],
  ![12, 5, 21, 13],
  ![13, 21, 5, 12],
  ![21, 13, 12, 5],
  ![6, 7, 5, 15],
  ![7, 6, 15, 5],
  ![5, 15, 6, 7],
  ![15, 5, 7, 6],
  ![6, 8, 4, 16],
  ![8, 6, 16, 4],
  ![4, 16, 6, 8],
  ![16, 4, 8, 6],
  ![6, 9, 3, 17],
  ![9, 6, 17, 3],
  ![3, 17, 6, 9],
  ![17, 3, 9, 6],
  ![6, 10, 2, 18],
  ![10, 6, 18, 2],
  ![2, 18, 6, 10],
  ![18, 2, 10, 6],
  ![6, 11, 1, 19],
  ![11, 6, 19, 1],
  ![1, 19, 6, 11],
  ![19, 1, 11, 6],
  ![6, 12, 0, 20],
  ![12, 6, 20, 0],
  ![0, 20, 6, 12],
  ![20, 0, 12, 6],
  ![6, 13, 14, 21],
  ![13, 6, 21, 14],
  ![14, 21, 6, 13],
  ![21, 14, 13, 6],
  ![7, 8, 6, 15],
  ![8, 7, 15, 6],
  ![6, 15, 7, 8],
  ![15, 6, 8, 7],
  ![7, 9, 5, 16],
  ![9, 7, 16, 5],
  ![5, 16, 7, 9],
  ![16, 5, 9, 7],
  ![7, 10, 4, 17],
  ![10, 7, 17, 4],
  ![4, 17, 7, 10],
  ![17, 4, 10, 7],
  ![7, 11, 3, 18],
  ![11, 7, 18, 3],
  ![3, 18, 7, 11],
  ![18, 3, 11, 7],
  ![7, 12, 2, 19],
  ![12, 7, 19, 2],
  ![2, 19, 7, 12],
  ![19, 2, 12, 7],
  ![7, 13, 1, 20],
  ![13, 7, 20, 1],
  ![1, 20, 7, 13],
  ![20, 1, 13, 7],
  ![7, 14, 0, 21],
  ![14, 7, 21, 0],
  ![0, 21, 7, 14],
  ![21, 0, 14, 7],
  ![8, 9, 7, 15],
  ![9, 8, 15, 7],
  ![7, 15, 8, 9],
  ![15, 7, 9, 8],
  ![8, 10, 6, 16],
  ![10, 8, 16, 6],
  ![6, 16, 8, 10],
  ![16, 6, 10, 8],
  ![8, 11, 5, 17],
  ![11, 8, 17, 5],
  ![5, 17, 8, 11],
  ![17, 5, 11, 8],
  ![8, 12, 4, 18],
  ![12, 8, 18, 4],
  ![4, 18, 8, 12],
  ![18, 4, 12, 8],
  ![8, 13, 3, 19],
  ![13, 8, 19, 3],
  ![3, 19, 8, 13],
  ![19, 3, 13, 8],
  ![8, 14, 2, 20],
  ![14, 8, 20, 2],
  ![2, 20, 8, 14],
  ![20, 2, 14, 8],
  ![8, 0, 1, 21],
  ![0, 8, 21, 1],
  ![1, 21, 8, 0],
  ![21, 1, 0, 8],
  ![9, 10, 8, 15],
  ![10, 9, 15, 8],
  ![8, 15, 9, 10],
  ![15, 8, 10, 9],
  ![9, 11, 7, 16],
  ![11, 9, 16, 7],
  ![7, 16, 9, 11],
  ![16, 7, 11, 9],
  ![9, 12, 6, 17],
  ![12, 9, 17, 6],
  ![6, 17, 9, 12],
  ![17, 6, 12, 9],
  ![9, 13, 5, 18],
  ![13, 9, 18, 5],
  ![5, 18, 9, 13],
  ![18, 5, 13, 9],
  ![9, 14, 4, 19],
  ![14, 9, 19, 4],
  ![4, 19, 9, 14],
  ![19, 4, 14, 9],
  ![9, 0, 3, 20],
  ![0, 9, 20, 3],
  ![3, 20, 9, 0],
  ![20, 3, 0, 9],
  ![9, 1, 2, 21],
  ![1, 9, 21, 2],
  ![2, 21, 9, 1],
  ![21, 2, 1, 9],
  ![10, 11, 9, 15],
  ![11, 10, 15, 9],
  ![9, 15, 10, 11],
  ![15, 9, 11, 10],
  ![10, 12, 8, 16],
  ![12, 10, 16, 8],
  ![8, 16, 10, 12],
  ![16, 8, 12, 10],
  ![10, 13, 7, 17],
  ![13, 10, 17, 7],
  ![7, 17, 10, 13],
  ![17, 7, 13, 10],
  ![10, 14, 6, 18],
  ![14, 10, 18, 6],
  ![6, 18, 10, 14],
  ![18, 6, 14, 10],
  ![10, 0, 5, 19],
  ![0, 10, 19, 5],
  ![5, 19, 10, 0],
  ![19, 5, 0, 10],
  ![10, 1, 4, 20],
  ![1, 10, 20, 4],
  ![4, 20, 10, 1],
  ![20, 4, 1, 10],
  ![10, 2, 3, 21],
  ![2, 10, 21, 3],
  ![3, 21, 10, 2],
  ![21, 3, 2, 10],
  ![11, 12, 10, 15],
  ![12, 11, 15, 10],
  ![10, 15, 11, 12],
  ![15, 10, 12, 11],
  ![11, 13, 9, 16],
  ![13, 11, 16, 9],
  ![9, 16, 11, 13],
  ![16, 9, 13, 11],
  ![11, 14, 8, 17],
  ![14, 11, 17, 8],
  ![8, 17, 11, 14],
  ![17, 8, 14, 11],
  ![11, 0, 7, 18],
  ![0, 11, 18, 7],
  ![7, 18, 11, 0],
  ![18, 7, 0, 11],
  ![11, 1, 6, 19],
  ![1, 11, 19, 6],
  ![6, 19, 11, 1],
  ![19, 6, 1, 11],
  ![11, 2, 5, 20],
  ![2, 11, 20, 5],
  ![5, 20, 11, 2],
  ![20, 5, 2, 11],
  ![11, 3, 4, 21],
  ![3, 11, 21, 4],
  ![4, 21, 11, 3],
  ![21, 4, 3, 11],
  ![12, 13, 11, 15],
  ![13, 12, 15, 11],
  ![11, 15, 12, 13],
  ![15, 11, 13, 12],
  ![12, 14, 10, 16],
  ![14, 12, 16, 10],
  ![10, 16, 12, 14],
  ![16, 10, 14, 12],
  ![12, 0, 9, 17],
  ![0, 12, 17, 9],
  ![9, 17, 12, 0],
  ![17, 9, 0, 12],
  ![12, 1, 8, 18],
  ![1, 12, 18, 8],
  ![8, 18, 12, 1],
  ![18, 8, 1, 12],
  ![12, 2, 7, 19],
  ![2, 12, 19, 7],
  ![7, 19, 12, 2],
  ![19, 7, 2, 12],
  ![12, 3, 6, 20],
  ![3, 12, 20, 6],
  ![6, 20, 12, 3],
  ![20, 6, 3, 12],
  ![12, 4, 5, 21],
  ![4, 12, 21, 5],
  ![5, 21, 12, 4],
  ![21, 5, 4, 12],
  ![13, 14, 12, 15],
  ![14, 13, 15, 12],
  ![12, 15, 13, 14],
  ![15, 12, 14, 13],
  ![13, 0, 11, 16],
  ![0, 13, 16, 11],
  ![11, 16, 13, 0],
  ![16, 11, 0, 13],
  ![13, 1, 10, 17],
  ![1, 13, 17, 10],
  ![10, 17, 13, 1],
  ![17, 10, 1, 13],
  ![13, 2, 9, 18],
  ![2, 13, 18, 9],
  ![9, 18, 13, 2],
  ![18, 9, 2, 13],
  ![13, 3, 8, 19],
  ![3, 13, 19, 8],
  ![8, 19, 13, 3],
  ![19, 8, 3, 13],
  ![13, 4, 7, 20],
  ![4, 13, 20, 7],
  ![7, 20, 13, 4],
  ![20, 7, 4, 13],
  ![13, 5, 6, 21],
  ![5, 13, 21, 6],
  ![6, 21, 13, 5],
  ![21, 6, 5, 13],
  ![14, 0, 13, 15],
  ![0, 14, 15, 13],
  ![13, 15, 14, 0],
  ![15, 13, 0, 14],
  ![14, 1, 12, 16],
  ![1, 14, 16, 12],
  ![12, 16, 14, 1],
  ![16, 12, 1, 14],
  ![14, 2, 11, 17],
  ![2, 14, 17, 11],
  ![11, 17, 14, 2],
  ![17, 11, 2, 14],
  ![14, 3, 10, 18],
  ![3, 14, 18, 10],
  ![10, 18, 14, 3],
  ![18, 10, 3, 14],
  ![14, 4, 9, 19],
  ![4, 14, 19, 9],
  ![9, 19, 14, 4],
  ![19, 9, 4, 14],
  ![14, 5, 8, 20],
  ![5, 14, 20, 8],
  ![8, 20, 14, 5],
  ![20, 8, 5, 14],
  ![14, 6, 7, 21],
  ![6, 14, 21, 7],
  ![7, 21, 14, 6],
  ![21, 7, 6, 14],
  ![15, 15, 15, 15],
  ![15, 16, 16, 17],
  ![15, 17, 17, 19],
  ![15, 18, 18, 21],
  ![15, 19, 19, 16],
  ![15, 20, 20, 18],
  ![15, 21, 21, 20],
  ![16, 15, 16, 16],
  ![16, 16, 17, 18],
  ![16, 17, 18, 20],
  ![16, 18, 19, 15],
  ![16, 19, 20, 17],
  ![16, 20, 21, 19],
  ![16, 21, 15, 21],
  ![17, 15, 17, 17],
  ![17, 16, 18, 19],
  ![17, 17, 19, 21],
  ![17, 18, 20, 16],
  ![17, 19, 21, 18],
  ![17, 20, 15, 20],
  ![17, 21, 16, 15],
  ![18, 15, 18, 18],
  ![18, 16, 19, 20],
  ![18, 17, 20, 15],
  ![18, 18, 21, 17],
  ![18, 19, 15, 19],
  ![18, 20, 16, 21],
  ![18, 21, 17, 16],
  ![19, 15, 19, 19],
  ![19, 16, 20, 21],
  ![19, 17, 21, 16],
  ![19, 18, 15, 18],
  ![19, 19, 16, 20],
  ![19, 20, 17, 15],
  ![19, 21, 18, 17],
  ![20, 15, 20, 20],
  ![20, 16, 21, 15],
  ![20, 17, 15, 17],
  ![20, 18, 16, 19],
  ![20, 19, 17, 21],
  ![20, 20, 18, 16],
  ![20, 21, 19, 18],
  ![21, 15, 21, 21],
  ![21, 16, 15, 16],
  ![21, 17, 16, 18],
  ![21, 18, 17, 20],
  ![21, 19, 18, 15],
  ![21, 20, 19, 17],
  ![21, 21, 20, 19]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem order22 : Nonempty (MOLS 22) := by
  refine exists_of_sorted_table rows22 (by rfl) ?_
  decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Products source


open scoped BigOperators

namespace MOLS.PairArrays

def HasFive (n : ℕ) : Prop :=
  ∃ row : (Fin n × Fin n) → Fin 5 → Fin n, CoversPairs row

theorem covers_relabel {I J A B K : Type*} {row : I → K → A}
    (h : CoversPairs row) (e : J ≃ I) (f : A ≃ B) :
    CoversPairs (fun r k => f (row (e r) k)) := by
  intro i j hij
  change Function.Bijective ((Equiv.prodCongr f f) ∘ (columns row i j) ∘ e)
  exact (Equiv.prodCongr f f).bijective.comp ((h i j hij).comp e.bijective)

theorem covers_product {I J A B K : Type*} {l : I → K → A} {r : J → K → B}
    (hl : CoversPairs l) (hr : CoversPairs r) :
    CoversPairs (fun p : I × J => fun k => (l p.1 k, r p.2 k)) := by
  intro i j hij
  let e := Equiv.prodCongr (Equiv.ofBijective (columns l i j) (hl i j hij))
    (Equiv.ofBijective (columns r i j) (hr i j hij))
  let f := Equiv.prodProdProdComm A A B B
  change Function.Bijective (f ∘ e)
  exact f.bijective.comp e.bijective

theorem hasFive_mul {a b : ℕ} (ha : HasFive a) (hb : HasFive b) : HasFive (a*b) := by
  obtain ⟨left, hl⟩ := ha
  obtain ⟨right, hr⟩ := hb
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let f := (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm (Fin a) (Fin b) (Fin a) (Fin b))
  exact ⟨_, covers_relabel (covers_product hl hr) f e.symm⟩

theorem hasFive_one : HasFive 1 := by
  refine ⟨fun _ _ => 0, ?_⟩
  exact fun _ _ _ => Function.bijective_of_subsingleton _

private theorem exists_outside {F : Type*} [Fintype F] (s : Finset F)
    (h : s.card < Fintype.card F) : ∃ a : F, a ∉ s := by
  classical
  by_contra! hall
  have he : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  simp [he] at h

theorem hasFive_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (lower : 4 ≤ p^k) :
    HasFive (p^k) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = p^k :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p k hk)
  have ht : ({0,1} : Finset F).card ≤ 2 :=
    (Finset.card_insert_le (0:F) {1}).trans (by simp)
  obtain ⟨a,ha⟩ := exists_outside ({0,1} : Finset F) (by omega)
  have hu : ({a,0,1} : Finset F).card ≤ 3 :=
    (Finset.card_insert_le a {0,1}).trans (by omega)
  obtain ⟨b,hb⟩ := exists_outside ({a,0,1} : Finset F) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  let e : Fin (p^k) ≃ F := (Fintype.equivFinOfCardEq card).symm
  refine ⟨_, covers_relabel (linearRows_covers (a := a) (b := b) ?_ ?_ ?_ ?_ ?_)
    (Equiv.prodCongr e e) e.symm⟩
  · exact isUnit_iff_ne_zero.mpr ha.1
  · exact isUnit_iff_ne_zero.mpr hb.2.1
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha.2)
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.2.2)
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.1)

theorem hasFive_prod {I : Type*} (s : Finset I) (q : I → ℕ)
    (h : ∀ i ∈ s, HasFive (q i)) : HasFive (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hasFive_one
  | @insert i b hi ih =>
    rw [Finset.prod_insert hi]
    exact hasFive_mul (h i (Finset.mem_insert_self i b))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasFive_of_prime_power_minimum {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, 4 ≤ p ^ n.factorization p) : HasFive n := by
  have fact := Nat.prod_factorization_pow_eq_self hn
  change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n at fact
  rw [← fact]
  apply hasFive_prod
  intro p hp
  have hk := Finsupp.mem_support_iff.mp hp
  rw [Nat.support_factorization] at hp
  exact hasFive_prime_power (Nat.prime_of_mem_primeFactors hp) hk (h p hp)

theorem hasFive_thirtysix_mul {g : ℕ} (hg : g ≠ 0) : HasFive (36*g) := by
  have hn : 36*g ≠ 0 := mul_ne_zero (by decide) hg
  refine hasFive_of_prime_power_minimum hn ?_
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < (36*g).factorization p := by
    have hs : p ∈ (36*g).factorization.support := by simpa only [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  by_cases h : 4 ≤ p
  · exact h.trans (Nat.le_self_pow hpos.ne' p)
  have hl := prime.two_le
  have cases : p = 2 ∨ p = 3 := by omega
  rcases cases with rfl | rfl
  · have div : 2^2 ∣ 36*g := (by decide : 2^2 ∣ 36).trans (dvd_mul_right _ _)
    have h₂ := (prime.pow_dvd_iff_le_factorization hn).mp div
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) h₂)
  · have div : 3^2 ∣ 36*g := (by decide : 3^2 ∣ 36).trans (dvd_mul_right _ _)
    have h₃ := (prime.pow_dvd_iff_le_factorization hn).mp div
    exact (by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_right (by decide) h₃)

theorem exists_four_mul_add_of_five {m x : ℕ}
    (hm : HasFive m) (hx : x ≤ m) (part : Nonempty (MOLS x)) :
    Nonempty (MOLS (4*m+x)) := by
  obtain ⟨row,cover⟩ := hm
  let kept : Set (Fin m) := {i | i.val < x}
  let ex : Fin x ≃ kept :=
    { toFun := fun i => ⟨Fin.castLE hx i, i.isLt⟩
      invFun := fun i => ⟨i.val.val,i.property⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  have cut : CoversPairs (fun (r : Fin m × Fin m) (i : Fin 4) => row r i.castSucc) := by
    intro i j h
    exact cover i.castSucc j.castSucc (fun he => h (Fin.ext (congrArg (fun v : Fin 5 => v.val) he)))
  exact Truncated.existence_four_mul_add (Equiv.refl _) kept ex row cover
    ⟨toMOLS (Equiv.refl _) cut⟩ part

theorem exists_order74 : Nonempty (MOLS 74) := by
  have h := hasFive_prime_power (by decide : Nat.Prime 2) (by decide : 4 ≠ 0) (by decide)
  exact exists_four_mul_add_of_five h (by decide : 10 ≤ 2^4) Constructions.exists_order_ten

end MOLS.PairArrays

end

section -- Reduction source


namespace MOLS.Constructions

theorem exists_of_ten_dvd {n : ℕ} (h : 10 ∣ n) : Nonempty (MOLS n) := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : 2 ∣ k
  · apply order_of_four_dvd
    omega
  · exact ⟨product orderTen (oddOrder k hk)⟩

/-- Exact residual problem after the order-two obstruction and the verified
constructions. In particular, the order-ten example also handles its odd
multiples. -/
theorem reduce_existence :
    (∀ {n : ℕ}, Nonempty (MOLS n) ↔ n ≠ 2 ∧ n ≠ 6) ↔
    (¬ Nonempty (MOLS 6)) ∧
      (∀ n : ℕ, n % 4 = 2 → ¬ 10 ∣ n → n ≠ 2 → n ≠ 6 → Nonempty (MOLS n)) := by
  constructor
  · intro h
    exact ⟨fun e => ((h (n := 6)).mp e).2 rfl, fun n _ _ h₂ h₆ => (h (n := n)).mpr ⟨h₂,h₆⟩⟩
  · rintro ⟨six, remaining⟩ n
    constructor
    · intro h
      exact ⟨fun e => not_order_two (e ▸ h), fun e => six (e ▸ h)⟩
    · rintro ⟨h₂, h₆⟩
      by_cases hr : n % 4 = 2
      · by_cases ht : 10 ∣ n
        · exact exists_of_ten_dvd ht
        · exact remaining n hr ht h₂ h₆
      · exact exists_of_not_two_mod_four hr

end MOLS.Constructions

end

section -- CycleSeeds source


namespace MOLS.PairArrays.Seeds

def reduceRow (n : ℕ) [NeZero n] (row : Fin 4 → ℕ) : Fin 4 → Fin n :=
  fun i => ⟨row i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Develop the base rows on the cyclic part, fill its diagonal, and fill the hole. -/
def cyclicExtension (n modulus extra : ℕ) [NeZero n]
    (base : List (Fin 4 → ℕ)) : List (Fin 4 → Fin n) :=
  ((List.range modulus).map (fun a _ => a) ++
    (List.range modulus).flatMap (fun s =>
      base.map (fun (row : Fin 4 → ℕ) (i : Fin 4) =>
        if row i < modulus then (row i + s) % modulus else row i)) ++
    (List.range extra).flatMap (fun a =>
      (List.range extra).map (fun b =>
        ![modulus+a, modulus+b, modulus+(a+b)%extra, modulus+(a+2*b)%extra]))
  ).map (reduceRow n)

/-- Base rows from Bose, Shrikhande and Parker (1960), Theorem 9, p. 199. -/
def theorem9Base (m : ℕ) : List (Fin 4 → ℕ) :=
  let p := 2*m+1
  (List.range m).flatMap fun j =>
    let a := j+1
    let b := p-a
    let x := p+j
    [![0,a,b,x], ![a,0,x,b], ![b,x,0,a], ![x,b,a,0]]

def theorem9Rows (n m : ℕ) [NeZero n] : List (Fin 4 → Fin n) :=
  cyclicExtension n (2*m+1) m (theorem9Base m)

def rotate (row : Fin 4 → ℕ) : List (Fin 4 → ℕ) :=
  List.ofFn fun s : Fin 4 => fun i : Fin 4 => row (i+s)

/-- Bose, Shrikhande and Parker (1960), Example (12), p. 201, read from the page. -/
def rows26 : List (Fin 4 → Fin 26) :=
  cyclicExtension 26 23 3 ([![0,3,8,12], ![0,6,20,16], ![0,2,12,7], ![0,1,16,2],
     ![23,0,20,19], ![24,0,17,6], ![25,0,8,21]].flatMap rotate)

end MOLS.PairArrays.Seeds

end

section -- FastCyclic source


namespace MOLS.PairArrays.Seeds

section Develop

variable {G A R : Type} [AddCommGroup G]

def translate (g : G) : G ⊕ A → G ⊕ A
  | .inl x => .inl (g+x)
  | .inr y => .inr y

def development (base : R → Fin 4 → G ⊕ A) (hole : A × A → Fin 4 → A) :
    G ⊕ ((G × R) ⊕ (A × A)) → Fin 4 → G ⊕ A
  | .inl g, _ => .inl g
  | .inr (.inl (g,r)), i => translate g (base r i)
  | .inr (.inr u), i => .inr (hole u i)

def hasDifference (a b : G ⊕ A) (d : G) : Prop :=
  match a,b with
  | .inl x,.inl y => y-x=d
  | _,_ => False

instance [DecidableEq G] (a b : G ⊕ A) (d : G) :
    Decidable (hasDifference a b d) := by
  cases a <;> cases b <;> unfold hasDifference <;> infer_instance

def hasCross (a b : G ⊕ A) (u : A) : Prop :=
  match a,b with
  | .inr y,.inl _ => y=u
  | _,_ => False

instance [DecidableEq A] (a b : G ⊕ A) (u : A) :
    Decidable (hasCross a b u) := by
  cases a <;> cases b <;> unfold hasCross <;> infer_instance

theorem development_surjective
    {base : R → Fin 4 → G ⊕ A} {hole : A × A → Fin 4 → A}
    (hc : CoversPairs hole)
    (differ : ∀ i j, i ≠ j → ∀ d : G, d ≠ 0 → ∃ r, hasDifference (base r i) (base r j) d)
    (cross : ∀ i j, i ≠ j → ∀ u : A, ∃ r, hasCross (base r i) (base r j) u)
    (i j : Fin 4) (hne : i ≠ j) : (columns (development base hole) i j).Surjective := by
  rintro ⟨x,y⟩
  rcases x with x | x <;> rcases y with y | y
  · by_cases equal : x = y
    · subst y
      exact ⟨.inl x,rfl⟩
    · have hd : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm equal)
      obtain ⟨r,hr⟩ := differ i j hne (y-x) hd
      cases ha : base r i with
      | inr u => simp [hasDifference,ha] at hr
      | inl a =>
        cases hb : base r j with
        | inr u => simp [hasDifference,ha,hb] at hr
        | inl b =>
          simp [hasDifference,ha,hb] at hr
          have shift_b : x-a+b=y := by
            calc
              x-a+b = x+(b-a) := by abel
              _ = y := by rw [hr]; abel
          refine ⟨.inr (.inl (x-a,r)),?_⟩
          simp [columns,development,translate,ha,hb,shift_b]
  · obtain ⟨r,hr⟩ := cross j i (Ne.symm hne) y
    cases ha : base r i with
    | inr u => cases hb : base r j <;> simp [hasCross,ha,hb] at hr
    | inl a =>
      cases hb : base r j with
      | inl u => simp [hasCross,ha,hb] at hr
      | inr b =>
        simp [hasCross,ha,hb] at hr
        refine ⟨.inr (.inl (x-a,r)),?_⟩
        simp [columns,development,translate,ha,hb,hr]
  · obtain ⟨r,hr⟩ := cross i j hne x
    cases hb : base r j with
    | inr u => cases ha : base r i <;> simp [hasCross,ha,hb] at hr
    | inl b =>
      cases ha : base r i with
      | inl u => simp [hasCross,ha,hb] at hr
      | inr a =>
        simp [hasCross,ha,hb] at hr
        refine ⟨.inr (.inl (y-b,r)),?_⟩
        simp [columns,development,translate,ha,hb,hr]
  · obtain ⟨r,hr⟩ := (hc i j hne).2 (x,y)
    exact ⟨.inr (.inr r), Prod.ext
      (congrArg Sum.inr (congrArg Prod.fst hr)) (congrArg Sum.inr (congrArg Prod.snd hr))⟩

theorem developed_mols {p m b : ℕ} [NeZero p] (hcount : p + (p*b + m*m) = (p+m)*(p+m))
    (base : Fin b → Fin 4 → ZMod p ⊕ Fin m) (hole : MOLS m)
    (differ : ∀ i j, i ≠ j → ∀ d : ZMod p, d ≠ 0 → ∃ r, hasDifference (base r i) (base r j) d)
    (cross : ∀ i j, i ≠ j → ∀ u : Fin m, ∃ r, hasCross (base r i) (base r j) u) :
    Nonempty (MOLS (p+m)) := by
  let row := development base (molsRows hole)
  have cover : CoversPairs row := by
    intro i j hne
    have hsurj := development_surjective (molsRows_covers hole) differ cross i j hne
    refine ⟨?_,hsurj⟩
    have hcard : Fintype.card (ZMod p ⊕ ((ZMod p × Fin b) ⊕ (Fin m × Fin m))) =
        Fintype.card ((ZMod p ⊕ Fin m) × (ZMod p ⊕ Fin m)) := by simpa [ZMod.card] using hcount
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj,hcard⟩ |>.1
  have cards : Fintype.card (Fin (p+m)) = Fintype.card (ZMod p ⊕ Fin m) := by simp [ZMod.card]
  exact ⟨toMOLS (Fintype.equivOfCardEq cards) (row := row) cover⟩

end Develop

end MOLS.PairArrays.Seeds

end

section -- FastBase source


namespace MOLS.PairArrays.Seeds

def decodeBase (p m b : ℕ) [NeZero m] (rows : List (Fin 4 → ℕ)) :
    Fin b → Fin 4 → ZMod p ⊕ Fin m :=
  fun r i =>
    let a := (rows.getD r.val (fun _ => 0)) i
    if a < p then .inl (a : ZMod p)
    else .inr ⟨(a-p)%m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

def source26Base : List (Fin 4 → ℕ) :=
  [![0,3,8,12], ![0,6,20,16], ![0,2,12,7], ![0,1,16,2],
     ![23,0,20,19], ![24,0,17,6], ![25,0,8,21]].flatMap rotate

end MOLS.PairArrays.Seeds

end

section -- Seed26 source


namespace MOLS.PairArrays.Seeds

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem order26 : Nonempty (MOLS 26) := by
  apply developed_mols (p := 23) (m := 3) (b := 28) (by decide)
    (decodeBase 23 3 28 source26Base) (Constructions.oddOrder 3 (by decide))
  · decide +kernel
  · decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Seed34 source


namespace MOLS.PairArrays.Seeds

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem order34 : Nonempty (MOLS 34) := by
  apply developed_mols (p := 23) (m := 11) (b := 44) (by decide)
    (decodeBase 23 11 44 (theorem9Base 11)) (Constructions.oddOrder 11 (by decide))
  · decide +kernel
  · decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Seed38 source


namespace MOLS.PairArrays.Seeds

/-- Packed rows of the independently constructed cyclic BIB(41;5) completion. -/
def packed38 : List ℕ := [
  676260, 1230908, 910568, 901528, 690856, 1225364, 1239430, 895910, 682426, 112710, 1715854, 594664,
  563246, 154898, 1705108, 1745903, 552019, 125393, 732615, 1287263, 966923, 957883, 747211, 1281719,
  1295785, 952265, 738781, 649914, 1760654, 181716, 1771791, 46629, 604811, 210835, 1756029, 5559,
  607956, 16030, 165066, 1022884, 1337828, 795112, 1342934, 35354, 988622, 802882, 1317478, 21146,
  1007936, 26548, 768916, 706269, 1817009, 238071, 1828146, 102984, 661166, 267190, 1812384, 61914,
  664311, 72385, 221421, 1078706, 82878, 1394182, 825474, 1064229, 1372371, 859903, 28387, 90987,
  1399289, 2181, 1043533, 1373263, 823137, 36689, 77501, 850541, 21723, 1044607, 55619, 762508,
  128706, 1873362, 278540, 720558, 1865840, 323952, 20066, 158845, 1884501, 3387, 714633, 1868549,
  274449, 49299, 118269, 293166, 7330, 716448, 110272, 1135061, 139233, 1450537, 881829, 1120584,
  1428726, 916258, 84742, 147342, 1455644, 58536, 1099888, 1429618, 879492, 93044, 133856, 906896,
  78078, 1100962, 111974, 818863, 185061, 1929717, 334895, 776913, 1922195, 380307, 76421, 215200,
  1940856, 59742, 770988, 1924904, 330804, 105654, 174624, 349521, 63685, 772803, 166627, 1191416,
  195588, 1506892, 938184, 1176939, 1485081, 972613, 141097, 203697, 1511999, 114891, 1156243, 1485973,
  935847, 149399, 190211, 963251, 134433, 1157317, 168329, 875218, 241416, 1986072, 391250, 833268,
  1978550, 436662, 132776, 271555, 1997211, 116097, 827343, 1981259, 387159, 162009, 230979, 405876,
  120040, 829158, 222982, 1247771, 251943, 1563247, 994539, 1233294, 1541436, 1028968, 197452, 260052,
  1568354, 171246, 1212598, 1542328, 992202, 205754, 246566, 1019606, 190788, 1213672, 224684, 931573,
  297771, 2042427, 447605, 889623, 2034905, 493017, 189131, 327910, 2053566, 172452, 883698, 2037614,
  443514, 218364, 287334, 462231, 176395, 885513, 279337, 1304126, 308298, 1619602, 1050894, 1289649,
  1597791, 1085323, 253807, 316407, 1624709, 227601, 1268953, 1598683, 1048557, 262109, 302921, 1075961,
  247143, 1270027, 281039, 518628, 941834, 342878, 945978, 244384, 500276, 353941, 938837, 228807,
  502681, 232729, 335367, 1360481, 364653, 1675957, 1107249, 1346004, 1654146, 1141678, 310162, 372762,
  1681064, 283956, 1325308, 1655038, 1104912, 318464, 359276, 1132316, 303498, 1326382, 337394, 574983,
  998189, 399233, 1002333, 300739, 556631, 410296, 995192, 285162, 559036, 289084, 391722, 1416836,
  421008, 1732312, 1163604, 1402359, 1710501, 1198033, 366517, 429117, 1737419, 340311, 1381663, 1711393,
  1161267, 374819, 415631, 1188671, 359853, 1382737, 393749, 631338, 1054544, 455588, 1058688, 357094,
  612986, 466651, 1051547, 341517, 615391, 345439, 448077, 1473191, 477363, 1788667, 1219959, 1458714,
  1766856, 1254388, 422872, 485472, 1793774, 396666, 1438018, 1767748, 1217622, 431174, 471986, 1245026,
  416208, 1439092, 450104, 687610, 401774, 1110892, 504716, 671467, 1097789, 523191, 18095, 412993,
  1115043, 10573, 659233, 1107560, 494126, 29234, 397872, 511196, 13282, 668934, 384580, 1529546,
  533718, 1845022, 1276314, 1515069, 1823211, 1310743, 479227, 541827, 1850129, 453021, 1494373, 1824103,
  1273977, 487529, 528341, 1301381, 472563, 1495447, 506459, 743965, 458129, 1167247, 561071, 727822,
  1154144, 579546, 74450, 469348, 1171398, 66928, 715588, 1163915, 550481, 85589, 454227, 567551,
  69637, 725289, 440935, 1585901, 590073, 1901377, 1332669, 1571424, 1879566, 1367098, 535582, 598182,
  1906484, 509376, 1550728, 1880458, 1330332, 543884, 584696, 1357736, 528918, 1551802, 562814, 800320,
  514484, 1223602, 617426, 784177, 1210499, 635901, 130805, 525703, 1227753, 123283, 771943, 1220270,
  606836, 141944, 510582, 623906, 125992, 781644, 497290, 1642256, 646428, 1957732, 1389024, 1627779,
  1935921, 1423453, 591937, 654537, 1962839, 565731, 1607083, 1936813, 1386687, 600239, 641051, 1414091,
  585273, 1608157, 619169, 856675, 570839, 1279957, 673781, 840532, 1266854, 692256, 187160, 582058,
  1284108, 179638, 828298, 1276625, 663191, 198299, 566937, 680261, 182347, 837999, 553645, 1698611,
  702783, 2014087, 1445379, 1684134, 1992276, 1479808, 648292, 710892, 2019194, 622086, 1663438, 1993168,
  1443042, 656594, 697406, 1470446, 641628, 1664512, 675524, 913030, 627194, 1336312, 730136, 896887,
  1323209, 748611, 243515, 638413, 1340463, 235993, 884653, 1332980, 719546, 254654, 623292, 736616,
  238702, 894354, 610000, 1754966, 759138, 2070442, 1501734, 1740489, 2048631, 1536163, 704647, 767247,
  2075549, 678441, 1719793, 2049523, 1499397, 712949, 753761, 1526801, 697983, 1720867, 731879, 969385,
  683549, 1392667, 786491, 953242, 1379564, 804966, 299870, 694768, 1396818, 292348, 941008, 1389335,
  775901, 311009, 679647, 792971, 295057, 950709, 666355, 1583169, 1777197, 809869, 1796844, 760622,
  1556418, 814938, 1775236, 734796, 1557158, 754332, 788076, 1025740, 739904, 1449022, 842846, 1009597,
  1435919, 861321, 356225, 751123, 1453173, 348703, 997363, 1445690, 832256, 367364, 736002, 849326,
  351412, 1007064, 722710, 1639524, 1833552, 866224, 1853199, 816977, 1612773, 871293, 1831591, 791151,
  1613513, 810687, 844431, 1082095, 796259, 1505377, 899201, 1065952, 1492274, 917676, 412580, 807478,
  1509528, 405058, 1053718, 1502045, 888611, 423719, 792357, 905681, 407767, 1063419, 779065, 1695879,
  1889907, 922579, 1909554, 873332, 1669128, 927648, 1887946, 847506, 1669868, 867042, 900786, 1138450,
  852614, 1561732, 955556, 1122307, 1548629, 974031, 468935, 863833, 1565883, 461413, 1110073, 1558400,
  944966, 480074, 848712, 962036, 464122, 1119774, 835420, 1752180, 923362, 1946246, 957258, 1725596,
  1921182, 984558, 46110, 928509, 1965909, 24299, 1702379, 1943655, 933463, 51217, 903861, 977623,
  25191, 1724817, 879165, 1194805, 908969, 1618087, 1011911, 1178662, 1604984, 1030386, 525290, 920188,
  1622238, 517768, 1166428, 1614755, 1001321, 536429, 905067, 1018391, 520477, 1176129, 891775, 1808535,
  979717, 2002601, 1013613, 1781951, 1977537, 1040913, 102465, 984864, 2022264, 80654, 1758734, 2000010,
  989818, 107572, 960216, 1033978, 81546, 1781172, 935520, 1251160, 965324, 1674442, 1068266, 1235017,
  1661339, 1086741, 581645, 976543, 1678593, 574123, 1222783, 1671110, 1057676, 592784, 961422, 1074746,
  576832, 1232484, 948130, 1864890, 1036072, 2058956, 1069968, 1838306, 2033892, 1097268, 158820, 1041219,
  2078619, 137009, 1815089, 2056365, 1046173, 163927, 1016571, 1090333, 137901, 1837527, 991875, 1307515,
  1021679, 1730797, 1124621, 1291372, 1717694, 1143096, 638000, 1032898, 1734948, 630478, 1279138, 1727465,
  1114031, 649139, 1017777, 1131101, 633187, 1288839, 1004485, 1147261, 1893847, 1072743, 1894661, 214491,
  1103083, 1091798, 1870722, 193364, 1125024, 194252, 1047694, 1363870, 1078034, 1787152, 1180976, 1347727,
  1774049, 1199451, 694355, 1089253, 1791303, 686833, 1335493, 1783820, 1170386, 705494, 1074132, 1187456,
  689542, 1345194, 1060840, 1203616, 1950202, 1129098, 1951016, 270846, 1159438, 1148153, 1927077, 249719,
  1181379, 250607, 1104049, 1420225, 1134389, 1843507, 1237331, 1404082, 1830404, 1255806, 750710, 1145608,
  1847658, 743188, 1391848, 1840175, 1226741, 761849, 1130487, 1243811, 745897, 1401549, 1117195, 1259971,
  2006557, 1185453, 2007371, 327201, 1215793, 1204508, 1983432, 306074, 1237734, 306962, 1160404, 1476580,
  1190744, 1899862, 1293686, 1460437, 1886759, 1312161, 807065, 1201963, 1904013, 799543, 1448203, 1896530,
  1283096, 818204, 1186842, 1300166, 802252, 1457904, 1173550, 1315712, 363280, 2062906, 1217254, 1293830,
  2031106, 1261492, 34624, 382682, 2063726, 9560, 1263484, 2038951, 1207435, 54287, 362429, 1240433,
  32033, 1271593, 330143, 1532935, 1247099, 1956217, 1350041, 1516792, 1943114, 1368516, 863420, 1258318,
  1960368, 855898, 1504558, 1952885, 1339451, 874559, 1243197, 1356521, 858607, 1514259, 1229905, 1296979,
  1327911, 418229, 1350185, 90409, 1264419, 418821, 1318661, 65915, 1272226, 88374, 386446, 1589290,
  1303454, 2012572, 1406396, 1573147, 1999469, 1424871, 919775, 1314673, 2016723, 912253, 1560913, 2009240,
  1395806, 930914, 1299552, 1412876, 914962, 1570614, 1286260, 1353334, 1384266, 474584, 1406540, 146764,
  1320774, 475176, 1375016, 122270, 1328581, 144729, 442801, 1645645, 1359809, 2068927, 1462751, 1629502,
  2055824, 1481226, 976130, 1371028, 2073078, 968608, 1617268, 2065595, 1452161, 987269, 1355907, 1469231,
  971317, 1626969, 1342615, 1409689, 1440621, 530939, 1462895, 203119, 1377129, 531531, 1431371, 178625,
  1384936, 201084, 499156, 1525832, 1683304, 1411946, 1685857, 1032067, 1508701, 1415831, 1673129, 1024963,
  1518358, 1027664, 1398848, 1465812, 257412, 1496972, 555522, 1441116, 1481928, 588700, 38574, 258486,
  1519250, 6774, 1427708, 1487346, 548898, 39394, 234980, 586291, 14619, 1432855, 220503, 1582187,
  1739659, 1468301, 1742212, 1088422, 1565056, 1472186, 1729484, 1081318, 1574713, 1084019, 1455203, 1522167,
  313767, 1553327, 611877, 1497471, 1538283, 645055, 94929, 314841, 1575605, 63129, 1484063, 1543701,
  605253, 95749, 291335, 642646, 70974, 1489210, 276858, 1638542, 1796014, 1524656, 1798567, 1144777,
  1621411, 1528541, 1785839, 1137673, 1631068, 1140374, 1511558, 1578522, 370122, 1609682, 668232, 1553826,
  1594638, 701410, 151284, 371196, 1631960, 119484, 1540418, 1600056, 661608, 152104, 347690, 699001,
  127329, 1545565, 333213, 1694610, 1196696, 1852348, 1567994, 1686613, 1811861, 1585229, 44595, 1199992,
  1854922, 31492, 1647442, 1841130, 1537244, 48746, 1194028, 1579769, 41263, 1677581, 1153485, 1634877,
  426477, 1666037, 724587, 1610181, 1650993, 757765, 207639, 427551, 1688315, 175839, 1596773, 1656411,
  717963, 208459, 404045, 755356, 183684, 1601920, 389568, 1750965, 1253051, 1908703, 1624349, 1742968,
  1868216, 1641584, 100950, 1256347, 1911277, 87847, 1703797, 1897485, 1593599, 105101, 1250383, 1636124,
  97618, 1733936, 1209840, 1691232, 482832, 1722392, 780942, 1666536, 1707348, 814120, 263994, 483906,
  1744670, 232194, 1653128, 1712766, 774318, 264814, 460400, 811711, 240039, 1658275, 445923, 1807320,
  1309406, 1965058, 1680704, 1799323, 1924571, 1697939, 157305, 1312702, 1967632, 144202, 1760152, 1953840,
  1649954, 161456, 1306738, 1692479, 153973, 1790291, 1266195, 1747587, 539187, 1778747, 837297, 1722891,
  1763703, 870475, 320349, 540261, 1801025, 288549, 1709483, 1769121, 830673, 321169, 516755, 868066,
  296394, 1714630, 502278, 1863675, 1365761, 2021413, 1737059, 1855678, 1980926, 1754294, 213660, 1369057,
  2023987, 200557, 1816507, 2010195, 1706309, 217811, 1363093, 1748834, 210328, 1846646, 1322550, 1803942,
  595542, 1835102, 893652, 1779246, 1820058, 926830, 376704, 596616, 1857380, 344904, 1765838, 1825476,
  887028, 377524, 573110, 924421, 352749, 1770985, 558633, 1920030, 1422116, 2077768, 1793414, 1912033,
  2037281, 1810649, 270015, 1425412, 2080342, 256912, 1872862, 2066550, 1762664, 274166, 1419448, 1805189,
  266683, 1903001, 1378905, 1860297, 651897, 1891457, 950007, 1835601, 1876413, 983185, 433059, 652971,
  1913735, 401259, 1822193, 1881831, 943383, 433879, 629465, 980776, 409104, 1827340, 614988, 1862309,
  1959323, 1475659, 1968388, 326180, 1819352, 1477435, 1928761, 313267, 1848545, 323035, 1435181, 1916652,
  708252, 1947812, 1006362, 1891956, 1932768, 1039540, 489414, 709326, 1970090, 457614, 1878548, 1938186,
  999738, 490234, 685820, 1037131, 465459, 1883695, 671343, 1918664, 2015678, 1532014, 2024743, 382535,
  1875707, 1533790, 1985116, 369622, 1904900, 379390, 1491536, 1973007, 764607, 2004167, 1062717, 1948311,
  1989123, 1095895, 545769, 765681, 2026445, 513969, 1934903, 1994541, 1056093, 546589, 742175, 1093486,
  521814, 1940050, 727698, 1975019, 2072033, 1588369, 2081098, 438890, 1932062, 1590145, 2041471, 425977,
  1961255, 435745, 1547891, 2029362, 820962, 2060522, 1119072, 2004666, 2045478, 1152250, 602124, 822036,
  2082800, 570324, 1991258, 2050896, 1112448, 602944, 798530, 1149841, 578169, 1996405, 784053, 1643576,
  1988046, 482220, 2017276, 53094, 1592664, 490989, 1975725, 12949, 1602876, 42216, 440114, 1206321,
  2052733, 854821, 2061021, 657833, 1169617, 876947, 2046739, 626679, 1174427, 634523, 839799, 1699931,
  2044401, 538575, 2073631, 109449, 1649019, 547344, 2032080, 69304, 1659231, 98571, 496469, 0,
  56355, 169065, 225420, 281775, 338130, 394485, 450840, 507195, 619905, 788970, 845325, 1014390,
  1070745, 1127100, 1183455, 1352520, 1408875, 1465230, 1521585, 1577940, 1634295, 1690650, 1803360, 1859715,
  1916070, 1972425, 2028780, 2085135
]

def rows38 : List (Fin 4 → Fin 38) :=
  packed38.map (fun value => reduceRow 38 (fun i => value / 38 ^ i.val))

-- Example (2), p. 193, independently generated cyclic BIB(41;5).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem order38 : Nonempty (MOLS 38) := by
  refine exists_of_sorted_table rows38 (by rfl) ?_
  decide

end MOLS.PairArrays.Seeds

end

section -- Seed46 source


namespace MOLS.PairArrays.Seeds

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem order46 : Nonempty (MOLS 46) := by
  apply developed_mols (p := 31) (m := 15) (b := 60) (by decide)
    (decodeBase 31 15 60 (theorem9Base 15)) (Constructions.oddOrder 15 (by decide))
  · decide +kernel
  · decide +kernel

end MOLS.PairArrays.Seeds

end

section -- Seed58 source


namespace MOLS.PairArrays.Seeds

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem order58 : Nonempty (MOLS 58) := by
  apply developed_mols (p := 39) (m := 19) (b := 76) (by decide)
    (decodeBase 39 19 76 (theorem9Base 19)) (Constructions.oddOrder 19 (by decide))
  · decide +kernel
  · decide +kernel

end MOLS.PairArrays.Seeds

end

section -- FiveSeeds source


namespace MOLS.PairArrays.Seeds

theorem five_orders (n : ℕ) (hn : n ∈ [26,34,38,46,58]) : Nonempty (MOLS n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact order26
  · exact order34
  · exact order38
  · exact order46
  · exact order58

end MOLS.PairArrays.Seeds

end

section -- PositiveCases source


namespace MOLS.PairArrays

def remainingSmallOrders : List ℕ := [26,34,38,46,58]

theorem remainingOrders_of_five
    (missing : ∀ n ∈ remainingSmallOrders, Nonempty (MOLS n))
    (n : ℕ) (lower : 14 ≤ n) (hmod : n % 4 = 2) (h10 : ¬ 10 ∣ n) :
    Nonempty (MOLS n) := by
  by_cases hge : 102 ≤ n
  · exact exists_large_of_three_seeds Seeds.order14 Seeds.order18 Seeds.order22 hge
  have alternatives : n = 14 ∨ n = 18 ∨ n = 22 ∨ n = 26 ∨ n = 34 ∨ n = 38 ∨ n = 42 ∨ n = 46 ∨ n = 54 ∨ n = 58 ∨ n = 62 ∨ n = 66 ∨ n = 74 ∨ n = 78 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨ n = 98 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Seeds.order14
  · exact Seeds.order18
  · exact Seeds.order22
  · exact missing 26 (by decide)
  · exact missing 34 (by decide)
  · exact missing 38 (by decide)
  · exact ⟨Constructions.product (Classical.choice Seeds.order14) (Constructions.oddOrder 3 (by decide))⟩
  · exact missing 46 (by decide)
  · exact ⟨Constructions.product (Classical.choice Seeds.order18) (Constructions.oddOrder 3 (by decide))⟩
  · exact missing 58 (by decide)
  · exact exists_four_mul_add_of_coprime_six (m := 13) (x := 10) (by decide) (by decide) (by decide) Constructions.exists_order_ten
  · exact ⟨Constructions.product (Classical.choice Seeds.order22) (Constructions.oddOrder 3 (by decide))⟩
  · exact exists_order74
  · exact exists_four_mul_add_of_coprime_six (m := 17) (x := 10) (by decide) (by decide) (by decide) Constructions.exists_order_ten
  · exact exists_four_mul_add_of_coprime_six (m := 17) (x := 14) (by decide) (by decide) (by decide) Seeds.order14
  · exact exists_four_mul_add_of_coprime_six (m := 19) (x := 10) (by decide) (by decide) (by decide) Constructions.exists_order_ten
  · exact exists_four_mul_add_of_coprime_six (m := 19) (x := 18) (by decide) (by decide) (by decide) Seeds.order18
  · exact ⟨Constructions.product (Classical.choice Seeds.order14) (Constructions.oddOrder 7 (by decide))⟩

theorem constructive_direction {n : ℕ} (h₂ : n ≠ 2) (h₆ : n ≠ 6) : Nonempty (MOLS n) := by
  by_cases hmod : n % 4 = 2
  · by_cases h10 : 10 ∣ n
    · exact Constructions.exists_of_ten_dvd h10
    · have ne10 : n ≠ 10 := by
        intro equality
        subst n
        exact h10 (dvd_refl 10)
      have lower : 14 ≤ n := by omega
      exact remainingOrders_of_five Seeds.five_orders n lower hmod h10
  · exact Constructions.exists_of_not_two_mod_four hmod

end MOLS.PairArrays

end


theorem solution {n : ℕ} (h : n ≠ 2 ∧ n ≠ 6) : Nonempty (MOLS n) :=
  MOLS.PairArrays.constructive_direction h.1 h.2
