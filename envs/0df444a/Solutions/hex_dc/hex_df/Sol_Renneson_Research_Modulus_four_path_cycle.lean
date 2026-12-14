-- Prove2me | solution 1 for Renneson.Research.Modulus.four_path_cycle
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:24:55.339132+00:00
-- url     : https://prove2.me/submissions/c929da50-0eaf-4666-8f6d-b5e7e2e1e371

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_46.hex_b4.Thm_Renneson_Research_Modulus_Path_rectangle
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- EndpointWitnesses
namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

end Research.Modulus.Witness
end

section -- FormalReduction.Gaps
namespace Research.Modulus
open Finset

/-- The gap permutation of a finite family of marks. A single
occupied position in a coset contributes the full order of g. -/
theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

/-- The subgroup coordinate is measured after subtracting one g for
every exterior label. -/
def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

/-- The successor permutation of exterior subsets. This applies to
any exterior sub-board avoiding the anchor g, independently of
the remaining core labels. -/
theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps

omit [NeZero N] in
/-- The unadjusted step includes the length gain. -/
theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step

theorem permutation_gains_sum_zero {I : Type*} [Fintype I] (f : Equiv.Perm I)
    (r : I → ℕ) : ∑ i, ((r (f i) : ℤ) - (r i : ℤ)) = 0 := by
  rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (r i : ℤ)),sub_self]

end Research.Modulus
end

section -- FormalReduction.Deletion
namespace Research.Modulus.Deletion
open Finset

variable {X : Type*} [DecidableEq X] {E : Finset X}

omit [DecidableEq X] in
theorem subset (S : Cube E) : S.val ⊆ E := mem_powerset.mp S.prop

def drop (S : Cube E) (i : X) : Cube E :=
  ⟨S.val.erase i,mem_powerset.mpr ((erase_subset _ _).trans (subset S))⟩

def removed (f : Cube E → Cube E) (S : Cube E) := S.val \ (f S).val
def added (f : Cube E → Cube E) (S : Cube E) := (f S).val \ S.val
def p (f : Cube E → Cube E) (S : Cube E) := (removed f S).card
def gain (f : Cube E → Cube E) (S : Cube E) : ℤ :=
  ((f S).val.card : ℤ) - S.val.card

theorem added_card (f : Cube E → Cube E) (S : Cube E) :
    ((added f S).card : ℤ) = p f S + gain f S := by
  have a := card_sdiff_add_card_inter S.val (f S).val
  have b := card_sdiff_add_card_inter (f S).val S.val
  rw [inter_comm] at b
  unfold added p removed gain
  omega

def receivers (f : Cube E → Cube E) (S : Cube E) :=
  (removed f S).image (drop S)

def senders (f : Cube E → Cube E) (active : Finset (Cube E)) (R : Cube E) :=
  active.filter fun S => R ∈ receivers f S

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

theorem drop_inj (S : Cube E) : Set.InjOn (drop S) ↑S.val := by
  intro i hi j hj e
  have eq : S.val.erase i = S.val.erase j := congrArg Subtype.val e
  by_contra ne
  exact notMem_erase i S.val (eq.symm ▸ (mem_erase.mpr ⟨ne,hi⟩))

theorem receivers_card (f : Cube E → Cube E) (S : Cube E) :
    (receivers f S).card = p f S := by
  exact card_image_of_injOn (fun _ hx _ hy =>
    drop_inj S (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

/-- The data of a sender over a fixed receiver. The sender
is recovered by inserting its private index. -/
structure Sends (f : Cube E → Cube E) (R S : Cube E) (i : X) : Prop where
  outside : i ∉ R.val
  source : S.val = insert i R.val
  absent : i ∉ (f S).val

theorem Sends.idx (h : Sends f R S i) : i ∈ S.val := by rw [h.source]; simp
theorem Sends.mem (h : Sends f R S i) : i ∈ E := subset S h.idx
theorem Sends.deleted (h : Sends f R S i) : i ∈ removed f S :=
  mem_sdiff.mpr ⟨h.idx,h.absent⟩
theorem Sends.pos (h : Sends f R S i) : 0 < p f S := card_pos.mpr ⟨i,h.deleted⟩

theorem Sends.eq (h : Sends f R S i) : S.val.val = i ::ₘ R.val.val := by
  rw [h.source,insert_val_of_notMem h.outside]

theorem Sends.ne (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) : i ≠ j := by
  rintro rfl
  exact ne (Subtype.ext (h.source.trans h'.source.symm))

theorem Sends.other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) :
    j ∉ S.val := by
  rw [h.source]
  simp [h'.outside,Ne.symm (h.ne h' ne)]

theorem sends_iff : R ∈ receivers f S ↔ ∃ i, Sends f R S i := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨i,notMem_erase _ _,(insert_erase hin).symm,hout⟩
  · rintro ⟨i,h⟩
    refine mem_image.mpr ⟨i,h.deleted,Subtype.ext ?_⟩
    change S.val.erase i = R.val
    rw [h.source,erase_insert h.outside]

/-- Every index in a family of siblings is distinct. -/
theorem sibling_indices {D : Finset (Cube E)}
    [Nonempty X] (family : ∀ S ∈ D, R ∈ receivers f S) :
    ∃ index : Cube E → X, (∀ S ∈ D, Sends f R S (index S)) ∧ Set.InjOn index ↑D := by
  classical
  choose! index hi using (fun S h => sends_iff.mp (family S h))
  refine ⟨index,hi,?_⟩
  intro S hs T ht e
  by_contra ne
  exact (hi S hs).ne (hi T ht) ne e

/-- Distinct forced sibling indices bound the number of additions. -/
theorem sibling_bound {D : Finset (Cube E)} {F : Finset (Cube E)}
    (indices : Cube E → X)
    (send : ∀ S ∈ D, Sends f R S (indices S))
    (inj : Set.InjOn indices ↑D) (hs : S ∈ D)
    (part : F ⊆ D) (forces : ∀ T ∈ F, S ≠ T → indices T ∈ (f S).val) :
    (F.card : ℤ) - 1 ≤ p f S + gain f S := by
  have sub : (F.erase S).image indices ⊆ added f S := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨forces T mem ne.symm,
      (send S hs).other (send T (part mem)) ne.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F.erase S) : Set (Cube E)) ⊆ ↑D from
    fun _ h => part (mem_of_mem_erase h)))] at le
  have bound : F.card ≤ (F.erase S).card + 1 := by
    by_cases h : S ∈ F
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  rw [← added_card]
  omega

/-- The sum of incoming weights is exactly the total sent. -/
theorem transfer (f : Cube E → Cube E) (D : Finset (Cube E)) (w : Cube E → ℚ)
    (pos : ∀ S ∈ D, 0 < p f S) :
    (∑ R, ∑ S ∈ senders f D R, w S / (p f S : ℚ)) = ∑ S ∈ D, w S := by
  simp only [senders,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S h
  rw [sum_ite_mem,univ_inter,sum_const,receivers_card,nsmul_eq_mul]
  have ne : (p f S : ℚ) ≠ 0 := by exact_mod_cast (pos S h).ne'
  field_simp

end Research.Modulus.Deletion
end

section -- FormalReduction.Swaps
namespace Research.Modulus.Deletion
open Finset

variable {N : ℕ} {A E : Finset (ZMod N)}
    {f : Cube E → Cube E} {R S T U : Cube E} {i j k : ZMod N}

theorem difference (f : Cube E → Cube E) (S : Cube E) :
    (added f S).val.sum - (removed f S).val.sum =
      (f S).val.val.sum - S.val.val.sum := by
  have as_sum (F : Finset (ZMod N)) : F.val.sum = ∑ x ∈ F, x := by
    change F.val.sum = (F.val.map id).sum
    rw [Multiset.map_id]
  rw [as_sum,as_sum,as_sum,as_sum]
  exact sum_sdiff_sub_sum_sdiff

theorem Sends.added_other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hj : j ∈ (f S).val) : j ∈ added f S := mem_sdiff.mpr ⟨hj,h.other h' ne⟩

private theorem fixed_sum {M L : Finset (ZMod N)} (hi : i ∈ M) (out : i ∉ L)
    (sub : L ⊆ M) (cap : M.card ≤ L.card + 1) :
    M.val.sum = i + L.val.sum := by
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rwa [card_insert_of_notMem out])
  rw [← eq,insert_val_of_notMem out,Multiset.sum_cons]

/-- A common residual part in both directions forces equal doubles. -/
theorem no_common_swap (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (L K : Finset (ZMod N))
    (il : i ∉ L) (jl : j ∉ L) (ik : i ∉ K) (jk : j ∉ K)
    (sl : L ⊆ removed f S) (tl : L ⊆ removed f T)
    (sk : K ⊆ added f S) (tk : K ⊆ added f T)
    (ps : p f S ≤ L.card + 1) (pt : p f T ≤ L.card + 1)
    (qs : (added f S).card ≤ K.card + 1) (qt : (added f T).card ≤ K.card + 1) : False := by
  rw [← difference,← difference,
    fixed_sum (h.added_other h' ne si) jk sk qs,fixed_sum h.deleted il sl ps,
    fixed_sum (h'.added_other h ne.symm tj) ik tk qt,fixed_sum h'.deleted jl tl pt] at same
  apply h.ne h' ne
  apply inj (outside h.mem) (outside h'.mem)
  change i+i = j+j
  linear_combination -same

/-- Two singleton-deletion siblings cannot swap their labels and add
just one further common sibling index. This is also the exceptional
case for gain-one translations in a cycle. -/
theorem no_common_third (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (sk : k ∈ (f S).val) (tk : k ∈ (f T).val)
    (ps : p f S ≤ 1) (pt : p f T ≤ 1)
    (qs : (added f S).card ≤ 2) (qt : (added f T).card ≤ 2) : False := by
  apply no_common_swap inj outside h h' st same si tj ∅ {k}
    (by simp) (by simp) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (empty_subset _) (empty_subset _)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simpa) (by simpa) (by simpa) (by simpa)

end Research.Modulus.Deletion
end

section -- FormalReduction.Payment
namespace Research.Modulus
open Finset

/-- Two equivalent decompositions into core and exterior words
agree in both parts if the first word was squarefree. -/
theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

namespace Path

theorem test_self (a : Step) : Test a a := by
  unfold Test
  rw [add_sub_cancel_right,add_sub_cancel_right]
  decide

/-- First split eights, then fours, then twos. This realizes every
permitted intermediate length with explicit counts. -/
theorem pay_counts {v t : ℤ} (pay : Pay v t) :
    ∃ a b c e : ℕ, (a : ℤ) + 2*b + 4*c + 8*e = v ∧
      (a : ℤ) + b + c + e = t := by
  unfold Pay at pay
  let q := v/8
  let b₀ := v%2
  let b₁ := (v/2)%2
  let b₂ := (v/4)%2
  let r := t-(q+b₀+b₁+b₂)
  let u := min q r
  let z := min (b₂+2*u) (r-u)
  let w := r-u-z
  have hu : 0 ≤ u ∧ u ≤ q := by unfold u r b₀ b₁ b₂ q; omega
  have hz : 0 ≤ z ∧ z ≤ b₂+2*u := by
    have := min_le_right q r
    unfold z
    have : 0 ≤ b₂ := by unfold b₂; omega
    omega
  have hw : 0 ≤ w ∧ w ≤ b₁+2*z := by unfold w z u r b₀ b₁ b₂ q; omega
  refine ⟨(b₀+2*w).toNat,(b₁+2*z-w).toNat,(b₂+2*u-z).toNat,(q-u).toNat,?_⟩
  have nn : 0 ≤ b₀ := by unfold b₀; omega
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  constructor
  · have isv : b₀+2*b₁+4*b₂+8*q = v := by unfold b₀ b₁ b₂ q; omega
    omega
  · unfold w r
    omega

/-- Each impossible pair of direct tests enforces the lower gap
and slope constraints, without any ambient size bound. -/
theorem slope {a : Step} (pos : 0 < a.1) (fwd : ¬ Test a 0) (rev : ¬ Test 0 a) :
    12 ≤ a.1 ∧ 7*a.2 < a.1 := by
  simp only [Test,Pay,value,Prod.fst_zero,Prod.snd_zero] at fwd rev
  omega

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

structure Core (A E : Finset (ZMod N)) (g : ZMod N) : Prop where
  valid : Valid A
  nd : [g,2*g,4*g,8*g].Nodup
  inside : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A
  exterior : E ⊆ A
  outside : ∀ x ∈ [g,2*g,4*g,8*g], x ∉ E

/-- If a payment exists, validity recovers both the original word
and the exact integer type. Equality modulo the order of g alone
would not be enough. -/
theorem Core.compare (h : Core A E g)
    {a b : Step} {U V : Multiset (ZMod N)}
    (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E) (sq : U.Nodup)
    (length : (U.card : ℤ) - V.card = a.2 - b.2)
    (sum : U.sum - V.sum = (value a - value b) • g) (can : Test a b) :
    a = b ∧ V = U := by
  obtain ⟨x,y,z,w,amt,cost⟩ := pay_counts can
  let C : Multiset (ZMod N) := ↑[g,2*g,4*g,8*g]
  let D := Multiset.replicate x g + Multiset.replicate y (2*g) +
    Multiset.replicate z (4*g) + Multiset.replicate w (8*g)
  have paid : ∀ t ∈ D, t ∈ C := by
    intro t ht
    simp only [D,Multiset.mem_add] at ht
    rcases ht with ((hx|hx)|hx)|hx <;> rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (15 + value a - value b) • g := by
    rw [← amt]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have cs : C.sum = (15 : ℤ) • g := by
    simp [C,zsmul_eq_mul]
    ring
  have total : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs,sub_smul,add_smul]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨same,eq⟩ := exterior_word_unique h.valid h.exterior
    (C := C) (D := D) (U := U) (V := V)
    (fun t ht => h.inside t (Multiset.mem_coe.mp ht))
    (fun t ht => h.outside t (Multiset.mem_coe.mp ht))
    paid old new (Multiset.coe_nodup.mpr h.nd) sq len total
  have one (t : ZMod N) (ht : t ∈ C) : D.count t = 1 := by
    rw [same]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr h.nd) ht
  have hx := one g (by simp [C])
  have hy := one (2*g) (by simp [C])
  have hz := one (4*g) (by simp [C])
  have hw := one (8*g) (by simp [C])
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨n12,n14,n18,_⟩,⟨n24,n28,_⟩,⟨n48,_⟩,_⟩ := nd
  simp [D,Multiset.count_replicate,n12,n14,n18,n24,n28,n48,
    Ne.symm n12,Ne.symm n14,Ne.symm n18,Ne.symm n24,Ne.symm n28,Ne.symm n48] at hx hy hz hw
  refine ⟨Prod.ext ?_ ?_,eq⟩ <;> unfold value at amt <;> omega

end Path
end Research.Modulus
end

section -- FormalReduction.Comparisons
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j : ZMod N}

structure Moves (A E : Finset (ZMod N)) (g : ZMod N)
    (f : Cube E → Cube E) (r : Cube E → Step) : Prop extends Core A E g where
  positive : ∀ S, 0 < (r S).1
  change : ∀ S, gain f S = (r S).2
  step : ∀ S, (f S).val.val.sum - S.val.val.sum = value (r S) • g

variable {f : Cube E → Cube E} {r : Cube E → Step} {R S T : Cube E}

theorem cube_inside (S : Cube E) : ∀ x ∈ S.val.val, x ∈ E :=
  fun _ hx => Deletion.subset S hx

/-- Direct comparison in both directions. -/
theorem Moves.feasible (m : Moves A E g f r) (S : Cube E) : Feasible (r S) := by
  have pos := m.positive S
  have fwd : ¬ Test (r S) 0 := by
    intro test
    have e := m.compare (cube_inside (f S)) (cube_inside S) (f S).val.nodup
      (by simpa [gain] using m.change S) (by simpa [value] using m.step S) test
    rw [e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  have rev : ¬ Test 0 (r S) := by
    intro test
    have e := m.compare (cube_inside S) (cube_inside (f S)) S.val.nodup
      (by have := m.change S; simp only [gain] at this; simp; omega)
      (by rw [show value 0 = 0 by rfl,zero_sub,neg_smul,←m.step S,neg_sub]) test
    rw [← e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  exact ⟨(slope pos fwd rev).1,(slope pos fwd rev).2,fwd,rev⟩

theorem Sends_source (h : Sends f R S i) :
    S.val.val = R.val.val + {i} := by rw [h.eq,add_comm,Multiset.singleton_add]

/-- Adjoining extra letters to put both sources over the same
word makes the displacements subtract exactly. Only the first
target is required to be squarefree. -/
theorem Moves.compare_moves (m : Moves A E g f r)
    {I J : Multiset (ZMod N)}
    (hi : ∀ x ∈ I, x ∈ E) (hj : ∀ x ∈ J, x ∈ E)
    (source : S.val.val + I = T.val.val + J)
    (sq : ((f S).val.val + I).Nodup) (test : Test (r S) (r T)) :
    (f T).val.val + J = (f S).val.val + I := by
  have inside {W : Cube E} {K : Multiset (ZMod N)} (h : ∀ x ∈ K, x ∈ E) :
      ∀ x ∈ W.val.val + K, x ∈ E := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a | a
    · exact cube_inside W x a
    · exact h x a
  refine (m.compare (inside hi) (inside hj) sq ?_ ?_ test).2
  · have card := congrArg Multiset.card source
    have cs := m.change S
    have ct := m.change T
    simp only [gain,Multiset.card_add,Finset.card_val] at card cs ct ⊢
    omega
  · have total := congrArg Multiset.sum source
    rw [Multiset.sum_add,Multiset.sum_add] at total
    rw [Multiset.sum_add,Multiset.sum_add,sub_smul]
    linear_combination m.step S - m.step T + total

/-- First directed receiver comparison. -/
theorem Moves.receiver (m : Moves A E g f r) (h : Sends f R S i) :
    ¬ Test (r S) (r R) := by
  intro test
  have eq := m.compare_moves (I := 0) (J := {i}) (S := S) (T := R)
    (by simp) (by simpa using h.mem) (by rw [add_zero,Sends_source h])
    (by rw [add_zero]; exact (f S).val.nodup) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [← eq]; simp
  exact h.absent (by simpa using mem)

/-- A reverse test forces the receiver to gain the deleted index. -/
theorem Moves.receiver_adds (m : Moves A E g f r) (h : Sends f R S i)
    (test : Test (r R) (r S)) : i ∈ (f R).val := by
  by_contra absent
  have eq := m.compare_moves (I := {i}) (J := 0) (S := R) (T := S)
    (by simpa using h.mem) (by simp) (by rw [add_zero,Sends_source h])
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f R).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [eq]; simp
  exact h.absent (by simpa using mem)

/-- Directed sibling comparison. -/
theorem Moves.sibling (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Test (r S) (r T)) : j ∈ (f S).val := by
  by_contra absent
  have eq := m.compare_moves (I := {j}) (J := {i}) (S := S) (T := T)
    (by simpa using h'.mem) (by simpa using h.mem)
    (by rw [Sends_source h,Sends_source h']; abel)
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f S).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + ({j} : Multiset (ZMod N)) := by rw [← eq]; simp
  simp [h.absent,h.ne h' ne] at mem

private theorem count_val (U : Finset (ZMod N)) (x : ZMod N) :
    U.val.count x = if x ∈ U then 1 else 0 := by
  split
  · exact Multiset.count_eq_one_of_mem U.nodup (by assumption)
  · exact Multiset.count_eq_zero_of_notMem (by assumption)

/-- A missing triple intersection makes both moves applicable to
the full exterior word when the receiver move is reversed. -/
theorem sibling_payment (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (ij : j ∈ (f S).val) (ji : i ∈ (f T).val)
    (miss : ¬ ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val) :
    S.val.val + T.val.val + (f R).val.val ≤
      E.val + (f S).val.val + (f T).val.val + R.val.val := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,count_val]
  by_cases xe : x ∈ E
  · by_cases xr : x ∈ R.val
    · have xs : x ∈ S.val := h.source.symm ▸ mem_insert_of_mem xr
      have xt : x ∈ T.val := h'.source.symm ▸ mem_insert_of_mem xr
      have covered : x ∈ (f R).val → x ∈ (f S).val ∨ x ∈ (f T).val := by
        intro hx
        by_contra! rem
        exact miss ⟨x,xr,hx,rem⟩
      simp only [if_pos xe,if_pos xr,if_pos xs,if_pos xt]
      split_ifs <;> first | omega | grind
    · by_cases xi : x = i
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h.idx,if_neg (h'.other h ne.symm),if_pos ji]
        split_ifs <;> omega
      by_cases xj : x = j
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h'.idx,if_neg (h.other h' ne),if_pos ij]
        split_ifs <;> omega
      simp only [h.source,h'.source,mem_insert,xi,xj,xr,or_self,if_false,if_pos xe]
      split_ifs <;> omega
  · have no (Z : Cube E) : x ∉ Z.val := fun hx => xe (Deletion.subset Z hx)
    simp [no,xe]

/-- Joint payment forces a common extra deletion in the receiver. -/
theorem Moves.joint (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Joint (r S) (r T) (r R)) :
    ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val := by
  by_contra miss
  obtain ⟨a,b,c,t⟩ := test
  have le := sibling_payment h h' ne (m.sibling h h' ne a) (m.sibling h' h ne.symm b) miss
  let L := S.val.val + T.val.val + (f R).val.val
  let H := E.val + (f S).val.val + (f T).val.val + R.val.val
  let V := H-L
  have eq : V + L = H := Multiset.sub_add_cancel le
  have old : ∀ x ∈ E.val, x ∈ E := fun _ hx => hx
  have new : ∀ x ∈ V, x ∈ E := by
    intro x hx
    have mem : x ∈ H := Multiset.mem_of_le (Multiset.sub_le_self ..) hx
    simp only [H,Multiset.mem_add] at mem
    rcases mem with ((hx|hx)|hx)|hx
    · exact hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
  apply c
  refine (m.compare old new E.nodup ?_ ?_ t).1
  · have length := congrArg Multiset.card eq
    have cs := m.change S
    have ct := m.change T
    have cr := m.change R
    simp only [H,L,Multiset.card_add,Finset.card_val,gain,Prod.snd_add] at length cs ct cr ⊢
    omega
  · have total := congrArg Multiset.sum eq
    simp only [H,L,Multiset.sum_add] at total
    have add : value (r S + r T) = value (r S) + value (r T) := by
      simp only [value,Prod.fst_add,Prod.snd_add]
      ring
    rw [add,sub_smul,add_smul]
    linear_combination m.step R - m.step S - m.step T - total
end Research.Modulus.Path
end

section -- FormalReduction.Pricing
namespace Research.Modulus.Path

theorem primary_facts : ∀ a ∈ primary, PrimaryFacts a := by decide +kernel

theorem secondary_pair {a b : Step} (ha : Secondary a) (hb : Secondary b) : Test a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem secondary_forces {t : Step} (ht : Secondary t) :
    ∀ a ∈ primary, ¬ Test a t → Test t a := by
  rcases ht with rfl | rfl <;> decide +kernel

theorem weight_off {a : Step} (h : a ∉ primary) : weight a = 0 := by
  simp [primary] at h
  simp [weight,h]

theorem fee_le_weight {a : Step} {p : ℕ} (h : 0 < p) : fee a p ≤ (weight a : ℚ) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  exact div_le_self (by positivity) hp

theorem denTwo_pos (first : Bool) (t a b : Step) : 0 < denTwo first t a b := by
  unfold denTwo
  split <;> omega

theorem denThree_pos (first : Bool) (t a b c : Step) : 0 < denThree first t a b c := by
  unfold denThree
  split <;> omega

theorem budget_mono (a : Step) {k l : ℕ} (h : k ≤ l) : budget a k ≤ budget a l := by
  apply add_le_add_right
  norm_cast
  by_cases hs : Secondary a
  · simp only [boost,hs,true_and]
    split_ifs <;> omega
  · simp [boost,hs]

theorem high_cost_fits {t : Step} (bound : 20 ≤ cost t) : Fits t := by
  have big : 15 ≤ allowance t := by unfold allowance; split <;> omega
  have le (k : ℕ) : (15 : ℚ) ≤ budget t k := by
    have big' : (15 : ℚ) ≤ allowance t := by exact_mod_cast big
    unfold budget
    linarith [show (0 : ℚ) ≤ boost t k by positivity]
  have fee_le (a : Step) (h : a ∈ primary) (p : ℕ) (pos : 0 < p) : fee a p ≤ 5 :=
    (fee_le_weight pos).trans (by exact_mod_cast (primary_facts a h).1)
  refine ⟨by omega,?_⟩
  intro a ha _
  refine ⟨le_trans ?_ (le 1),le_trans ?_ (le 4),?_⟩
  · have := (primary_facts a ha).1
    exact_mod_cast (show weight a ≤ 15 by omega)
  · have := (primary_facts a ha).2.1
    exact_mod_cast (show largeCap a ≤ 15 by omega)
  intro b hb _
  constructor
  · unfold billTwo
    linarith [fee_le a ha _ (denTwo_pos true t a b),fee_le b hb _ (denTwo_pos false t b a),le 2]
  intro c hc _
  unfold billThree
  linarith [fee_le a ha _ (denThree_pos true t a b c),
    fee_le b hb _ (denThree_pos false t b a c),fee_le c hc _ (denThree_pos false t c a b),le 3]

/-- Every remaining receiver lies in this small rectangle. -/
theorem compact_range {t : Step} (hc : cost t < 20) (hf : Feasible t) :
    12 ≤ t.1 ∧ t.1 < 51 ∧ -12 ≤ t.2 ∧ t.2 < 8 := by
  obtain ⟨hm,hd,_⟩ := hf
  unfold cost at hc
  omega

end Research.Modulus.Path
end

section -- FormalReduction.ShortBounds
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j k : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

theorem Moves.delta_eq (m : Moves A E g f r) (same : r S = r T) :
    (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum := by
  rw [m.step,m.step,same]

theorem Moves.pair_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) :
    hit (r S) (r T) ≤ (p f S : ℤ) + (r S).2 := by
  rw [← m.change,← added_card]
  unfold hit
  split
  · have := card_pos.mpr ⟨j,h.added_other h' ne (m.sibling h h' ne (by assumption))⟩
    omega
  · omega

theorem Moves.triple_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) :
    hit (r S) (r T) + hit (r S) (r U) ≤ (p f S : ℤ) + (r S).2 := by
  by_cases a : Test (r S) (r T)
  · by_cases b : Test (r S) (r U)
    · have sub : ({j,k} : Finset (ZMod N)) ⊆ added f S :=
        insert_subset (h.added_other h' st (m.sibling h h' st a))
          (singleton_subset_iff.mpr (h.added_other h'' su (m.sibling h h'' su b)))
      have le := card_le_card sub
      rw [card_pair (h'.ne h'' tu)] at le
      rw [← m.change,← added_card]
      simp only [hit,if_pos a,if_pos b]
      omega
    · simpa only [hit,if_neg b,add_zero] using m.pair_cost h h' st
  · simpa only [hit,if_neg a,zero_add] using m.pair_cost h h'' su

theorem Moves.joint_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (joint : Joint (r S) (r T) (r R)) :
    2 ≤ p f S := by
  obtain ⟨z,hz,_,no,_⟩ := m.joint h h' ne joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have old : z ∈ S.val := h.source.symm ▸ mem_insert_of_mem hz
  have sub : ({i,z} : Finset (ZMod N)) ⊆ removed f S :=
    insert_subset h.deleted (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨old,no⟩))
  exact (card_pair iz).symm.le.trans (card_le_card sub)

/-- Two unit deletions would swap the two indices, contradicting
injectivity of doubling directly. -/
theorem Moves.red_pair (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hs : r S = red) (ht : r T = red) (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have eq := hs.trans ht.symm
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' ne (by rw [eq]; exact test_self _)
  have tj := m.sibling h' h ne.symm (by rw [eq]; exact test_self _)
  exact no_common_swap inj m.exterior h h' ne (m.delta_eq eq) si tj ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (empty_subset _) (empty_subset _)
    (empty_subset _) (empty_subset _) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)

/-- For homogeneous red triples the common deletion supplied by
the joint test makes all residual parts identical in a putative
pair of two-deletion moves. -/
theorem Moves.red_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = red) (ht : r T = red) (hu : r U = red)
    (joint : Joint (r S) (r T) (r R)) (larger : p f T ≤ p f S) : 3 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' st joint.1
  have tj := m.sibling h' h st.symm joint.2.1
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  obtain ⟨z,hz,_,zs,zt⟩ := m.joint h h' st joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have jz : j ≠ z := fun e => h'.outside (e.symm ▸ hz)
  have delS : z ∈ removed f S := mem_sdiff.mpr ⟨h.source.symm ▸ mem_insert_of_mem hz,zs⟩
  have delT : z ∈ removed f T := mem_sdiff.mpr ⟨h'.source.symm ▸ mem_insert_of_mem hz,zt⟩
  exact no_common_swap inj m.exterior h h' st (m.delta_eq (hs.trans ht.symm)) si tj {z} {k}
    (by simp [iz]) (by simp [jz]) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (singleton_subset_iff.mpr delS) (singleton_subset_iff.mpr delT)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

theorem Moves.high_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = high) (ht : r T = high) (hu : r U = high)
    (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show high.2 = 1 from rfl] at qs
  rw [m.change,ht,show high.2 = 1 from rfl] at qt
  have si := m.sibling h h' st (by rw [hs,ht]; exact test_self _)
  have tj := m.sibling h' h st.symm (by rw [ht,hs]; exact test_self _)
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  exact no_common_third inj m.exterior h h' h'' st su tu (m.delta_eq (hs.trans ht.symm))
    si tj sk tk (by omega) (by omega) (by omega) (by omega)

theorem Moves.denTwo_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denTwo first (r R) (r S) (r T) ≤ p f S := by
  apply max_le
  · split
    · rename_i e
      rcases e with joint | ⟨hf,hs,ht⟩
      · exact m.joint_cost h h' ne joint
      · exact m.red_pair inj h h' ne hs ht (larger hf)
    · exact h.pos
  · have := m.pair_cost h h' ne
    omega

theorem Moves.denThree_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denThree first (r R) (r S) (r T) (r U) ≤ p f S := by
  apply max_le
  · unfold special
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu,joint⟩ := e
      exact m.red_triple inj h h' h'' st su tu hs ht hu joint (larger hf)
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu⟩ := e
      exact m.high_triple inj h h' h'' st su tu hs ht hu (larger hf)
    · exact h.pos
  · apply max_le
    · split
      · rename_i e
        rcases e with e | e
        · exact m.joint_cost h h' st e
        · exact m.joint_cost h h'' su e
      · exact h.pos
    · have := m.triple_cost h h' h'' st su tu
      omega

theorem fee_anti {a : Step} {p q : ℕ} (h : 0 < p) (e : p ≤ q) :
    fee a q ≤ fee a p := by
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h) (by exact_mod_cast e)

end Research.Modulus.Path
end

section -- FormalReduction.PriceCheck
namespace Research.Modulus.Path

theorem finite_prices {t : Step} (ok : Feasible t) :
    Fits t ∧ (cost t < 16 → ∀ a, Secondary a → Test a t) := by
  by_cases b : cost t < 20
  · have limits := compact_range b ok
    let i : Fin 39 := ⟨(t.1-12).toNat,by omega⟩
    let j : Fin 20 := ⟨(t.2+12).toNat,by omega⟩
    have e : ((i.val : ℤ)+12,(j.val : ℤ)-12) = t := by
      apply Prod.ext <;> dsimp only [i,j] <;> omega
    have tested := rectangle i j
    rw [e] at tested
    obtain ⟨fits,small⟩ := tested ok b
    refine ⟨fits,?_⟩
    intro low a ha
    rcases ha with rfl | rfl
    · exact (small low).1
    · exact (small low).2
  exact ⟨high_cost_fits (by omega),fun h => False.elim (by omega)⟩

end Research.Modulus.Path
end

section -- FormalReduction.LocalFees
namespace Research.Modulus
open Finset

/-- A common counting cap on weighted reciprocals. The number n
may exceed the actual size of the family. -/
theorem reciprocal_cap {I : Type*} (D : Finset I) (w p : I → ℕ) {n C : ℕ}
    (size : D.card ≤ n) (pos : ∀ i ∈ D, 0 < p i)
    (bound : ∀ i ∈ D, n * w i ≤ C * p i) :
    (∑ i ∈ D, (w i : ℚ) / p i) ≤ (C : ℚ) := by
  by_cases zero : n = 0
  · have eq : D = ∅ := card_eq_zero.mp (by omega)
    simp [eq]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  have item (i : I) (hi : i ∈ D) : (w i : ℚ) / p i ≤ C / (n : ℚ) := by
    have hp : (0 : ℚ) < p i := by exact_mod_cast pos i hi
    apply (div_le_div_iff₀ hp hn).mpr
    rw [mul_comm (w i : ℚ)]
    exact_mod_cast bound i hi
  refine (sum_le_card_nsmul D _ _ item).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn,mul_comm (C : ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

namespace Path
open Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

def Eligible (f : Cube E → Cube E) (r : Cube E → Step) (R S : Cube E) : Prop :=
  r S ∈ primary ∧ R ∈ receivers f S

theorem Moves.fits (m : Moves A E g f r) (R : Cube E) : Fits (r R) :=
  (finite_prices (m.feasible R)).1

theorem Moves.allowed (m : Moves A E g f r) (h : Eligible f r R S) : ¬ Test (r S) (r R) := by
  obtain ⟨_,send⟩ := sends_iff.mp h.2
  exact m.receiver send

theorem Moves.one_fee (m : Moves A E g f r) (hs : Eligible f r R S) :
    fee (r S) (p f S) ≤ budget (r R) 1 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  exact (fee_le_weight h.pos).trans (((m.fits R).2 _ hs.1 (m.allowed hs)).1)

theorem Moves.two_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T)
    (ne : S ≠ T) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) ≤ budget (r R) 2 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  have bill := (((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)).1
  apply le_trans _ bill
  apply add_le_add
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h h' ne true (fun _ => larger))
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h' h ne.symm false (by simp))

theorem Moves.three_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T) (hu : Eligible f r R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) + fee (r U) (p f U) ≤ budget (r R) 3 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  obtain ⟨_,h''⟩ := sends_iff.mp hu.2
  have pair := ((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)
  apply le_trans _ (pair.2 _ hu.1 (m.allowed hu))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h h' h'' st su tu true (fun _ => larger))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h' h h'' st.symm tu su false (by simp))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h'' h h' su.symm tu.symm st false (by simp))

theorem Moves.short_fees (m : Moves A E g f r) (inj : DoubleInj A)
    {D : Finset (Cube E)} (family : ∀ S ∈ D, Eligible f r R S) (small : D.card < 4) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  by_cases zero : D.card = 0
  · rw [zero,card_eq_zero.mp zero,sum_empty]
    have nn : (0 : ℚ) ≤ allowance (r R) := by exact_mod_cast (m.fits R).1
    unfold budget
    exact add_nonneg nn (by positivity)
  obtain ⟨S,hs,top⟩ := exists_max_image D (p f) (card_pos.mp (by omega))
  have rest := card_erase_add_one hs
  rw [← sum_erase_add _ _ hs,add_comm]
  interval_cases h : D.card
  · contradiction
  · have eq : D.erase S = ∅ := card_eq_zero.mp (by omega)
    rw [eq,sum_empty,add_zero]
    exact m.one_fee (family _ hs)
  · obtain ⟨T,eq⟩ := card_eq_one.mp (show (D.erase S).card = 1 by omega)
    have mem : T ∈ D.erase S := by rw [eq]; simp
    obtain ⟨ne,ht⟩ := mem_erase.mp mem
    rw [eq,sum_singleton]
    exact m.two_fees inj (family _ hs) (family _ ht) ne.symm (top _ ht)
  · obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (D.erase S).card = 2 by omega)
    have mt : T ∈ D.erase S := by rw [eq]; simp
    have mu : U ∈ D.erase S := by rw [eq]; simp
    obtain ⟨st,ht⟩ := mem_erase.mp mt
    obtain ⟨su,hu⟩ := mem_erase.mp mu
    rw [eq,sum_pair tu,← add_assoc]
    exact m.three_fees inj (family _ hs) (family _ ht) (family _ hu)
      st.symm su.symm tu (top _ ht)

end Path
end Research.Modulus
end

section -- FormalReduction.LargeFees
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}
    {D : Finset (Cube E)}

theorem send_pos (h : R ∈ receivers f S) : 0 < p f S := by
  obtain ⟨_,send⟩ := sends_iff.mp h
  exact send.pos

theorem Moves.forced_additions (m : Moves A E g f r)
    (send : ∀ S ∈ D, R ∈ receivers f S)
    (hs : S ∈ D) (forced : ∀ T ∈ D, Test (r S) (r T)) :
    (D.card : ℤ)-1 ≤ p f S + (r S).2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices send
  rw [← m.change]
  exact sibling_bound index h inj hs (Subset.refl _) fun T ht st =>
    m.sibling (h S hs) (h T ht) st (forced T ht)

/-- Total contribution of a pure (13,-1) group is at most one. -/
theorem Moves.low_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (all : ∀ S ∈ D, r S = low) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ 1 := by
  rw [← Nat.cast_one (R := ℚ)]
  apply reciprocal_cap D (fun S => weight (r S)) (p f) le_rfl
  · exact fun S hs => send_pos (family _ hs).2
  intro S hs
  have le := m.forced_additions (fun T ht => (family _ ht).2) hs
    (fun T ht => by rw [all _ hs,all _ ht]; exact test_self _)
  rw [all _ hs,show low.2 = -1 from rfl] at le
  rw [all _ hs,show weight low = 1 by decide,mul_one,one_mul]
  omega

/-- At least four siblings. Seven units suffice when gain one is
absent, and eight suffice in general. -/
theorem large_item {a : Step} {k d C : ℕ} (prim : a ∈ primary)
    (many : 4 ≤ k) (den : (k : ℤ)-1 ≤ d + a.2) (cap : 7 ≤ C) (highCap : a = high → 8 ≤ C) :
    k * weight a ≤ C*d ∧ (k-1) * weight a ≤ (C-1)*d := by
  by_cases h : a = high
  · have hc := highCap h
    rw [h,show high.2 = 1 from rfl] at den
    rw [h,show weight high = 4 by decide]
    exact ⟨(show k*4 ≤ 8*d by omega).trans (Nat.mul_le_mul_right d hc),
      (show (k-1)*4 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d (by omega))⟩
  have facts := primary_facts a prim
  have neg := facts.2.2.1.resolve_left h
  exact ⟨(Nat.mul_le_mul_left k facts.1).trans
      ((show k*5 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d cap)),
    (Nat.mul_le_mul_left (k-1) facts.1).trans
      ((show (k-1)*5 ≤ 6*d by omega).trans (Nat.mul_le_mul_right d (by omega)))⟩

theorem Moves.large_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (many : 4 ≤ D.card) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  have table (S) (hs : S ∈ D) : (largeCap (r S) : ℚ) ≤ budget (r R) D.card :=
    (((m.fits R).2 _ (family _ hs).1 (m.allowed (family _ hs))).2.1).trans
      (budget_mono _ many)
  have pay (S) (hs : S ∈ D) := send_pos (family _ hs).2
  by_cases all : ∀ S ∈ D, r S = low
  · obtain ⟨S,hs⟩ := card_pos.mp (by omega : 0 < D.card)
    have h := table S hs
    rw [all _ hs,show largeCap low = 1 by decide,Nat.cast_one] at h
    exact (m.low_fees family all).trans h
  push Not at all
  obtain ⟨S,hs,diff⟩ := all
  let C : ℕ := if ∃ T ∈ D, r T = high then 8 else 7
  have cap : 7 ≤ C := by unfold C; split <;> omega
  have hcap (T) (ht : T ∈ D) (eq : r T = high) : 8 ≤ C := by
    exact le_of_eq (if_pos (show ∃ T ∈ D, r T = high from ⟨T,ht,eq⟩)).symm
  have base : (C : ℚ) ≤ budget (r R) D.card := by
    unfold C
    split
    · rename_i h
      obtain ⟨T,ht,eq⟩ := h
      have h := table T ht
      rwa [eq,show largeCap high = 8 by decide] at h
    · rename_i h
      have nh : r S ≠ high := fun e => h ⟨S,hs,e⟩
      simpa [largeCap,diff,nh] using table S hs
  have item (T) (ht : T ∈ D) (ne : r T ≠ low) :
      D.card * weight (r T) ≤ C*p f T ∧ (D.card-1) * weight (r T) ≤ (C-1)*p f T := by
    have facts := primary_facts _ (family T ht).1
    have den := m.forced_additions (fun U hu => (family _ hu).2) ht
      (fun U hu => (facts.2.2.2.1.resolve_left ne) _ (family U hu).1)
    exact large_item (family T ht).1 many den cap (hcap T ht)
  let L := D.filter (fun T => r T = low)
  have sub : L ⊆ D := filter_subset _ _
  apply le_trans _ base
  by_cases zero : L = ∅
  · apply reciprocal_cap D (fun T => weight (r T)) (p f) le_rfl pay
    intro T ht
    have notin : T ∉ L := by simp [zero]
    exact (item T ht (fun e => notin (mem_filter.mpr ⟨ht,e⟩))).1
  have lo : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
  have less : (D \ L).card ≤ D.card - 1 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have lower := m.low_fees (D := L) (fun T ht => family T (sub ht))
    (fun _ ht => (mem_filter.mp ht).2)
  have other : (∑ T ∈ D \ L, fee (r T) (p f T)) ≤ ((C-1 : ℕ) : ℚ) := by
    apply reciprocal_cap _ (fun T => weight (r T)) (p f) less
      (fun _ ht => pay _ (mem_sdiff.mp ht).1)
    intro T ht
    obtain ⟨mem,notin⟩ := mem_sdiff.mp ht
    exact (item T mem (fun e => notin (mem_filter.mpr ⟨mem,e⟩))).2
  rw [← sum_sdiff sub]
  rw [Nat.cast_sub (by omega : 1 ≤ C),Nat.cast_one] at other
  linarith

theorem Moves.primary_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (family : ∀ S ∈ D, Eligible f r R S) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  rcases lt_or_ge D.card 4 with h | h
  · exact m.short_fees inj family h
  · exact m.large_fees family h

theorem Moves.secondary_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Secondary (r S) ∧ R ∈ receivers f S) :
    (∑ S ∈ D, (1 : ℚ) / p f S) ≤ if 16 ≤ cost (r R) then 5 else 0 := by
  split
  · rw [← Nat.cast_ofNat (R := ℚ) (n := 5)]
    have send := fun S hs => (family S hs).2
    have bound (S) (hs : S ∈ D) : D.card * 1 ≤ 5 * p f S := by
      have le := m.forced_additions send hs (fun T ht => secondary_pair (family _ hs).1 (family _ ht).1)
      have := send_pos (send S hs)
      rcases (family _ hs).1 with e | e <;> rw [e] at le <;> dsimp at le <;> omega
    simpa using reciprocal_cap D (fun _ => 1) (p f) le_rfl (fun S hs => send_pos (send S hs)) bound
  · rename_i small
    have empty : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨_,h⟩ := sends_iff.mp (family S hs).2
      exact m.receiver h ((finite_prices (m.feasible R)).2 (by omega) _ (family S hs).1)
    simp [empty]

/-- If the secondary credit is used, enough forced additions
force the receiver itself to send out one unit. -/
theorem Moves.boost_pos (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S)
    (secondary : Secondary (r R)) (large : (r R).2 < D.card) : 0 < p f R := by
  obtain ⟨index,hi,inj⟩ := sibling_indices (fun S hs => (family S hs).2)
  have sub : D.image index ⊆ added f R := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    have hr := secondary_forces secondary _ (family _ hs).1 (m.allowed (family _ hs))
    exact mem_sdiff.mpr ⟨m.receiver_adds (hi _ hs) hr,(hi _ hs).outside⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  have eq := added_card f R
  rw [m.change] at eq
  omega

end Research.Modulus.Path
end

section -- FormalReduction.Balance
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}

/-- A primary move with no deletion forces the next label. -/
theorem Moves.primary_sends (m : Moves A E g f r) (absent : 16*g ∉ A)
    (active : r S ∈ primary) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  rw [m.change] at size
  have delta := (difference f S).trans (m.step S)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  have hit (x : ZMod N) (hx : x ∈ [g,2*g,4*g,8*g]) (eq : 16*g = x) : False :=
    absent (eq.symm ▸ m.inside x hx)
  rcases (primary_facts _ active).2.2.2.2 with neg | hi | re | mid | last
  · omega
  · rw [hi,show high.2 = 1 from rfl] at size
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
    have mem : x ∈ A := m.exterior (Deletion.subset (f S)
      (mem_sdiff.mp (show x ∈ added f S by rw [hx]; simp)).1)
    rw [hi,show value high = 16 by decide,hx] at delta
    have e : x = 16*g := by simpa [zsmul_eq_mul] using delta
    exact absent (e ▸ mem)
  · rw [re,show red.2 = 0 from rfl] at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,re,show value red = 12 by decide] at delta
    have eq : 0 = 12*g := by simpa [zsmul_eq_mul] using delta
    exact hit (4*g) (by simp) (by linear_combination -eq)
  · rw [mid] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,mid] at delta
    have eq : 0 = 14*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit (2*g) (by simp) (by linear_combination -eq)
  · rw [last] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,last] at delta
    have eq : 0 = 15*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit g (by simp) (by linear_combination -eq)

def firstSet (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => r S ∈ primary)

def secondSet (f : Cube E → Cube E) (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => Secondary (r S) ∧ 0 < p f S)

theorem first_eligible (hs : S ∈ senders f (firstSet r) R) : Eligible f r R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2,send⟩

theorem second_eligible (hs : S ∈ senders f (secondSet f r) R) :
    Secondary (r S) ∧ R ∈ receivers f S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2.1,send⟩

theorem Moves.boost_le (m : Moves A E g f r) (R : Cube E) :
    (boost (r R) (senders f (firstSet r) R).card : ℚ) ≤
      if R ∈ secondSet f r then 1 else 0 := by
  unfold boost
  split
  · rename_i h
    have pos := m.boost_pos (D := senders f (firstSet r) R)
      (fun _ hs => first_eligible hs) h.1 h.2
    have mem : R ∈ secondSet f r := mem_filter.mpr ⟨mem_univ _,h.1,pos⟩
    rw [if_pos mem,Nat.cast_one]
  · rw [Nat.cast_zero]
    split <;> norm_num

/-- Incoming weight at each mask is at most its gap cost plus
the two kinds of outgoing weight. -/
theorem Moves.local_balance (m : Moves A E g f r) (inj : DoubleInj A) (R : Cube E) :
    (∑ S ∈ senders f (firstSet r) R, fee (r S) (p f S)) +
    (∑ S ∈ senders f (secondSet f r) R, (1 : ℚ) / p f S) ≤
    (cost (r R) : ℚ) + weight (r R) + (if R ∈ secondSet f r then 1 else 0) := by
  have first := m.primary_fees inj (D := senders f (firstSet r) R) (fun _ hs => first_eligible hs)
  have second := m.secondary_fees (D := senders f (secondSet f r) R) (fun _ hs => second_eligible hs)
  have bump := m.boost_le R
  unfold budget allowance at first
  by_cases h : 16 ≤ cost (r R)
  · rw [if_pos h] at first second
    push_cast at first
    linarith
  · rw [if_neg h] at first second
    push_cast at first
    linarith

/-- All sent weights cancel, leaving nonnegative total gap cost. -/
theorem Moves.nonnegative_cost (m : Moves A E g f r) (inj : DoubleInj A)
    (absent : 16*g ∉ A) : 0 ≤ ∑ S, cost (r S) := by
  have total := sum_le_sum (s := univ) (fun R _ => m.local_balance inj R)
  have first := transfer f (firstSet r) (fun S => (weight (r S) : ℚ))
    (fun _ hs => m.primary_sends absent (mem_filter.mp hs).2)
  have second := transfer f (secondSet f r) (fun _ => (1 : ℚ))
    (fun _ hs => (mem_filter.mp hs).2.2)
  have zero : ∑ S ∈ firstSet r, (weight (r S) : ℚ) = ∑ S, (weight (r S) : ℚ) := by
    rw [firstSet,sum_filter]
    apply sum_congr rfl
    intro S _
    split
    · rfl
    · rw [weight_off (by assumption),Nat.cast_zero]
  have ones : ∑ S, (if S ∈ secondSet f r then (1 : ℚ) else 0) =
      ∑ _S ∈ secondSet f r, (1 : ℚ) := by rw [sum_ite_mem,univ_inter]
  simp only [sum_add_distrib,fee] at total
  rw [first,second,zero,ones] at total
  have le : (0 : ℚ) ≤ ∑ S, (cost (r S) : ℚ) := by linarith
  exact_mod_cast le

end Research.Modulus.Path
end

section -- FormalReduction.Extension
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

namespace Path

theorem Moves.gap_total {f : Equiv.Perm (Cube E)} {r : Cube E → Step}
    (m : Moves A E g f r) (inj : DoubleInj A) (absent : 16*g ∉ A) :
    16 * (2 : ℤ)^E.card ≤ ∑ S, (r S).1 := by
  have gains : ∑ S, (r S).2 = 0 := by
    simp_rw [← m.change]
    exact permutation_gains_sum_zero f (fun S => S.val.card)
  have total := m.nonnegative_cost inj absent
  simp only [cost,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,gains,
    Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at total
  linarith

variable [NeZero N]

theorem Core.extension (h : Core A E g) (inj : DoubleInj A)
    (short : N < 16 * 2^E.card) : 16*g ∈ A := by
  by_contra absent
  obtain ⟨f,d,pos,step,bound,_⟩ :=
    exterior_gaps h.valid (h.inside g (by simp)) h.exterior (h.outside g (by simp))
  let r (S : Cube E) : Step := (d S,gain f S)
  have m : Moves A E g f r := by
    refine ⟨h,fun S => ?_,fun S => rfl,fun S => ?_⟩
    · change 0 < (d S : ℤ)
      exact_mod_cast pos S
    · rw [extMark_step (step S)]
      simp only [value,r,gain]
      rw [← add_sub_assoc]
  have total : (16 : ℤ)*2^E.card ≤ ∑ S, (d S : ℤ) := m.gap_total inj absent
  have main : 16*2^E.card ≤ ∑ S, d S := by exact_mod_cast total
  exact (not_le_of_gt short) (main.trans bound)

end Path

/-- Four consecutive distinct doubling labels force the next label.
This conclusion includes the case where that next label equals zero. -/
theorem four_path_extension [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    16*g ∈ A := by
  let C := [g,2*g,4*g,8*g].toFinset
  let E := A \ C
  have sub : C ⊆ A := fun _ h => path _ (List.mem_toFinset.mp h)
  have size : C.card = 4 := List.toFinset_card_of_nodup nd
  have eq : E.card + 4 = A.card := size ▸ card_sdiff_add_card_eq_card sub
  have h : Path.Core A E g := ⟨hv,nd,path,sdiff_subset,
    fun _ hx he => (mem_sdiff.mp he).2 (List.mem_toFinset.mpr hx)⟩
  apply h.extension inj
  rw [← eq,pow_add,mul_comm] at short
  exact short

theorem double_window (inj : DoubleInj A) (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) (next : 16*g ∈ A) :
    (∀ x ∈ [2*g,2*(2*g),4*(2*g),8*(2*g)], x ∈ A) ∧
    [2*g,2*(2*g),4*(2*g),8*(2*g)].Nodup := by
  constructor
  · intro x hx
    simp only [show 2*(2*g) = 4*g by ring,show 4*(2*g) = 8*g by ring,
      show 8*(2*g) = 16*g by ring,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact next | exact path _ (by simp)
  have d := nd.map_on (f := fun x => x+x) fun x hx y hy => inj (path _ hx) (path _ hy)
  simp only [List.map_cons,List.map_nil,← two_mul] at d
  rwa [show 4*(2*g) = 2*(4*g) by ring,
    show 8*(2*g) = 2*(8*g) by ring]

/-- Every further member of the orbit remains in the board. -/
theorem four_path_iterates [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup)
    (k : ℕ) : (2 : ZMod N)^k*g ∈ A := by
  induction k generalizing g with
  | zero => simpa using path g (by simp)
  | succ k ih =>
    obtain ⟨mem,d⟩ := double_window inj path nd (four_path_extension short hv inj path nd)
    rw [pow_succ,mul_assoc]
    exact ih mem d

/-- A stable set containing all four given labels. No primitive
root or divisibility hypothesis is needed. -/
theorem four_path_cycle [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∃ C ⊆ A, 4 ≤ C.card ∧ C.image (fun x => x+x) = C := by
  classical
  let reach (x : ZMod N) := ∃ k : ℕ, (2 : ZMod N)^k*g = x
  let C := A.filter reach
  have sub : C ⊆ A := filter_subset _ _
  have mem (k : ℕ) : (2 : ZMod N)^k*g ∈ C :=
    mem_filter.mpr ⟨four_path_iterates short hv inj path nd k, k,rfl⟩
  have contains : [g,2*g,4*g,8*g].toFinset ⊆ C := by
    intro x hx
    have e := List.mem_toFinset.mp hx
    simp at e
    rcases e with rfl | rfl | rfl | rfl
    · simpa using mem 0
    · simpa using mem 1
    · simpa [show (2 : ZMod N)^2 = 4 by ring] using mem 2
    · simpa [show (2 : ZMod N)^3 = 8 by ring] using mem 3
  have bound := card_le_card contains
  rw [List.toFinset_card_of_nodup nd] at bound
  refine ⟨C,sub,bound,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2
    rw [← two_mul,← mul_assoc,← pow_succ']
    exact mem _
  · rw [card_image_of_injOn (inj.mono (show (↑C : Set (ZMod N)) ⊆ ↑A from fun _ hx => sub hx))]

end Research.Modulus
end

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.four_path_cycle := @Renneson.Research.Modulus.four_path_cycle
