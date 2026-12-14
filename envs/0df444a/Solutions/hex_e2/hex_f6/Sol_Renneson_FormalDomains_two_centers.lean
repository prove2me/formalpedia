-- Prove2me | solution 1 for Renneson.FormalDomains.two_centers
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:27:33.683021+00:00
-- url     : https://prove2.me/submissions/4f11ea14-c5e8-4504-a22a-3b4bd2d49ccd

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_62.hex_03.Thm_Renneson_FormalDomains_Pair_impossible
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_cb.hex_e2.Thm_Renneson_Research_Modulus_SignedRows_Fixed_balanced_strict
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

end
end FormalCuts
end

section -- FormalRows.Fixed
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

end
end Research.Modulus.SignedRows
end

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

end
end FormalExchange
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- The only possible obstruction to injective doubling in a cyclic
group is its unique nonzero involution, including for odd moduli. -/
theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

end Cyclic
end Research.Modulus
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

end Research.Modulus
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

end
end FormalCenters
end

section -- FormalCenters.Splits
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {w v : Multiset (ZMod M)} {r s : ℕ}

def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)

lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩

lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c

lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'

lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel

lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c

lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA

lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy

lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k

lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))

end
end FormalCenters
end

section -- FormalRows.Cube
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}

theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (C.powerset.filter (fun T => Matches C T L R)).card = 2^(C \ (L ∪ R)).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ L) (fun W _ => W ∪ (L ∩ C))
  · intro T ht
    obtain ⟨sub,_,dis⟩ := mem_filter.mp ht
    rw [mem_powerset]
    intro x h
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_powerset.mp sub mem,fun e =>
      disjoint_right.mp dis mem ((mem_union.mp e).resolve_left no)⟩
  · intro W hw
    have ws := mem_powerset.mp hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ws.trans sdiff_subset) inter_subset_right),
      subset_union_right,disjoint_left.mpr ?_⟩
    intro x hr hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ws h)).2 (mem_union_right _ hr)
    · exact disjoint_right.mp d hr (mem_inter.mp h).1
  · intro T ht
    obtain ⟨sub,pos,_⟩ := mem_filter.mp ht
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).1
      · exact pos h
    · intro h
      by_cases hl : x ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_powerset.mp sub h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hl⟩)
  · intro W hw
    ext x
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_sdiff.mp h
      exact (mem_union.mp hu).resolve_right (fun a => hl (mem_inter.mp a).1)
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun a =>
        (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ a)⟩

theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (2:ℚ)^(C \ (L ∪ R)).card * mass (L \ C).card (R \ C).card =
      2^C.card * mass L.card R.card := by
  have eq : (C \ (L ∪ R)).card + (L.card + R.card) =
      C.card + ((L \ C).card + (R \ C).card) := by
    have e := card_sdiff_add_card_inter C (L ∪ R)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right),inter_comm C L,inter_comm C R] at e
    have := card_sdiff_add_card_inter L C
    have := card_sdiff_add_card_inter R C
    omega
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,eq]

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

end
end
end Research.Modulus.SignedRows
end

section -- FormalDomains.Masks
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

def density (A : Finset (ZMod M)) (X : Finset ι) : ℚ := X.card / (2:ℚ)^A.card

def pos (B : Finset (ZMod M)) (r : Rule M) := r.1 \ B
def neg (B : Finset (ZMod M)) (r : Rule M) := r.2 \ B

structure Masks (A : Finset (ZMod M)) (X : Finset ι) (z : ZMod M) where
  left : ι → Finset (ZMod M)
  right : ι → Finset (ZMod M)
  first : ∀ i ∈ X, left i ⊆ A
  second : ∀ i ∈ X, right i ⊆ A
  length : ∀ i ∈ X, (left i).card = (right i).card
  sum : ∀ i ∈ X, disp (left i) (right i) = z
  unique : Set.InjOn left ↑X

namespace Masks

def signs (h : Masks A X z) (i : ι) : Rule M :=
  (h.left i \ h.right i,h.right i \ h.left i)

def rows (h : Masks A X z) := X.image h.signs

def Frozen (h : Masks A X z) (B : Finset (ZMod M)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ x ∈ B,
    (x ∈ h.left i ↔ x ∈ h.left j) ∨ (x ∈ h.right i ↔ x ∈ h.right j)

theorem signs_mem (h : Masks A X z) {i : ι} (hi : i ∈ X) :
    h.signs i ∈ h.rows := mem_image_of_mem _ hi

theorem fixed (h : Masks A X z) : Fixed A h.rows Prod.fst Prod.snd z := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.first i hi)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.second i hi)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  · exact fun _ _ _ _ e f => Prod.ext e f
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    apply Eq.trans _ (h.sum i hi)
    simp only [signs,disp,val_sum_id]
    exact sum_sdiff_sub_sum_sdiff

theorem balanced (h : Masks A X z) (r) (hr : r ∈ h.rows) : r.1.card = r.2.card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have a := card_sdiff_add_card_inter (h.left i) (h.right i)
  have b := card_sdiff_add_card_inter (h.right i) (h.left i)
  rw [inter_comm,h.length i hi] at a
  unfold signs
  dsimp only
  omega

theorem residual_disj (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    Disjoint (pos B r) (neg B r) := (h.fixed.disj r hr).mono sdiff_subset sdiff_subset

theorem recover (h : Masks A X z) (freeze : h.Frozen B) {i j : ι}
    (hi : i ∈ X) (hj : j ∈ X) (same : h.signs i = h.signs j)
    (free : h.left i \ B = h.left j \ B) : i = j := by
  apply h.unique hi hj
  ext x
  by_cases xb : x ∈ B
  · rcases freeze i hi j hj x xb with eq | eq
    · exact eq
    have e : x ∈ h.left i \ h.right i ↔ x ∈ h.left j \ h.right j :=
      Finset.ext_iff.mp (congrArg Prod.fst same) x
    have d : x ∈ h.right i \ h.left i ↔ x ∈ h.right j \ h.left j :=
      Finset.ext_iff.mp (congrArg Prod.snd same) x
    rw [mem_sdiff,mem_sdiff] at e d
    tauto
  have e := Finset.ext_iff.mp free x
  simpa [xb] using e

def fibers (_h : Masks A X z) (B : Finset (ZMod M)) (r : Rule M) :=
  (A \ B).powerset.filter fun T => Matches (A \ B) T (pos B r) (neg B r)

theorem tags (h : Masks A X z) (freeze : h.Frozen B) :
    X.card ≤ (h.rows.sigma (h.fibers B)).card := by
  apply card_le_card_of_injOn (fun i => ⟨h.signs i,h.left i \ B⟩)
  · intro i hi
    refine mem_sigma.mpr ⟨h.signs_mem hi,mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (h.first i hi) (Subset.refl _)),?_,?_⟩⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,b⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
  · intro i hi j hj e
    have a : h.signs i = h.signs j := congrArg Sigma.fst e
    have b : h.left i \ B = h.left j \ B :=
      congrArg (fun p : Σ _ : Rule M, Finset (ZMod M) => p.2) e
    exact h.recover freeze hi hj a b

theorem fiber_card (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    ((h.fibers B r).card : ℚ) = 2^(A \ B).card * mass (pos B r).card (neg B r).card := by
  have dis := h.residual_disj B r hr
  have fp : pos B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.pos r hr) (Subset.refl _)
  have fq : neg B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.neg r hr) (Subset.refl _)
  have eq := match_mass dis (A \ B)
  rw [sdiff_eq_empty_iff_subset.mpr fp,sdiff_eq_empty_iff_subset.mpr fq,
    card_empty,show mass 0 0 = 1 by norm_num [mass],mul_one] at eq
  rw [fibers,match_count dis,Nat.cast_pow,Nat.cast_ofNat]
  exact eq

/-- Each pinned position contributes its factor one half, even
when that position cancels from the reduced signs. -/
theorem count (h : Masks A X z) (sub : B ⊆ A) (freeze : h.Frozen B) :
    2^B.card * density A X ≤ total h.rows (pos B) (neg B) := by
  have bound : (X.card : ℚ) ≤ (h.rows.sigma (h.fibers B)).card := by
    exact_mod_cast h.tags freeze
  rw [card_sigma,Nat.cast_sum] at bound
  have all : (X.card : ℚ) ≤ 2^(A \ B).card * total h.rows (pos B) (neg B) := by
    rw [total,mul_sum]
    exact bound.trans (sum_le_sum (fun r hr => (h.fiber_card B r hr).le))
  rw [density,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left all (show (0:ℚ) ≤ 2^B.card by positivity)
  rw [← mul_assoc,← pow_add,add_comm B.card,card_sdiff_add_card_eq_card sub,mul_comm (2^A.card : ℚ)] at scaled
  exact scaled

end Masks
end
end FormalDomains
end

section -- FormalDomains.Parity
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

def sig (S : Finset (ZMod M)) : Grid M := (S.val.sum,S.card)

def reflect (A : Finset (ZMod M)) (x : Grid M) : Grid M := sig A - x
def reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) := X.image (reflect A)

@[simp] theorem reflect_reflect (A : Finset (ZMod M)) (x : Grid M) :
    reflect A (reflect A x) = x := sub_sub_cancel ..

@[simp] theorem density_reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) :
    density A (reflSet A X) = density A X := by
  rw [density,density,reflSet,card_image_of_injective]
  exact Function.LeftInverse.injective (reflect_reflect A)

section
variable [NeZero M]

end

namespace Frame

end Frame
end
end FormalDomains
end

section -- FormalDomains.Domains
namespace FormalDomains
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d b : ZMod M}

omit [NeZero M] in
theorem shifted_active (board : Board A) (mem : b ∈ domain A c) (big : 3 ≤ (domain A c).card) :
    Active (shift A b) (b-c) := by
  refine ⟨shift_board board _,?_,?_⟩
  · rw [neg_sub,shift_domain,mem_shift,zero_add]; exact mem
  · rw [neg_sub,shift_domain,shift_size]; exact big

theorem disjoint_domains (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : 4 ≤ (domain A c).card) (hd : 3 ≤ (domain A d).card) :
    Disjoint (domain A c) (domain A d) := by
  apply disjoint_left.mpr
  intro b bc bd
  have a := shifted_active board bc ((by decide : 3 ≤ 4).trans hc)
  have e := shifted_active board bd hd
  have h : Pair (shift A b) (b-c) (b-d) := ⟨a,e,mt sub_right_inj.mp hne⟩
  exact h.impossible (by rwa [shift_size]) (by rwa [neg_sub,shift_domain,shift_size])

end
end FormalDomains
end

section -- FormalDomains.Retained
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {s x y z : ZMod M} {l m n e : ℕ}

def tag (s x : ZMod M) (l : ℕ) : Grid M := (x-(l/2) • s,l)

def need (n l : ℕ) := (n/2 + 1 - l)/2

def Spend (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop :=
  ∀ q ≤ need A.card l, ∃ w, Supported A w ∧ w.sum = x + q • s ∧
    w.card = l + 2*q ∧ (0 < e + q → ¬ w.Nodup)

structure Retained (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop where
  small : e ≤ 1
  first : Spend A s x l e
  partner : ∃ y m, x + y = A.val.sum + e • s ∧ l + m = A.card + 2*e ∧ Spend A s y m e

theorem Spend.initial (a : Spend A s x l e) :
    ∃ w, Supported A w ∧ w.sum = x ∧ w.card = l ∧ (0 < e → ¬w.Nodup) := by
  simpa using a 0 (Nat.zero_le _)

theorem tag_diff (h : tag s x l = tag s z n) (less : n < l) :
    ∃ q > 0, l = n + 2*q ∧ x = z + q • s := by
  have par := (ZMod.natCast_eq_natCast_iff' l n 2).mp (congrArg Prod.snd h)
  let q := l/2-n/2
  have eq : l/2 = n/2 + q := by unfold q; omega
  have e : x - (l/2) • s = z - (n/2) • s := congrArg Prod.fst h
  rw [eq,add_smul] at e
  exact ⟨q,by omega,by omega,by linear_combination e⟩

/-- After accounting for any prepayment, the two available
capacities add up to the deficit, including when n is odd. -/
theorem enough {q N : ℕ} (tot : n+2*q+m = N+2*e) (qpos : 0 < q) (small : e ≤ 1) :
    ∃ i ≤ need N n, ∃ j ≤ need N m, i+j+e = q := by
  refine ⟨min (q-e) (need N n),min_le_right _ _,q-e-min (q-e) (need N n),?_,?_⟩ <;>
    unfold need <;> omega

theorem Retained.shorter (a : Retained A s x l e) (valid : Valid A)
    {f : ℕ} (b : Spend A s z n f) (eq : tag s x l = tag s z n) : l ≤ n := by
  by_contra! less
  obtain ⟨q,hq,len,sum⟩ := tag_diff eq less
  obtain ⟨y,m,sy,ly,by'⟩ := a.partner
  rw [len] at ly
  obtain ⟨i,hi,j,hj,cost⟩ := enough ly hq a.small
  obtain ⟨u,hu,su,cu,du⟩ := b i hi
  obtain ⟨w,hw,sw,cw,dw⟩ := by' j hj
  have count : (u+w).card = A.val.card := by
    rw [Multiset.card_add,cu,cw,card_val]; omega
  have ev : (u+w).sum = A.val.sum := by
    rw [Multiset.sum_add,su,sw]
    rw [sum,← cost,add_smul,add_smul] at sy
    linear_combination sy
  have word := subword_eq_of_valid valid le_rfl (hu.add hw) count ev
  have nd := A.nodup
  rw [← word,Multiset.nodup_add] at nd
  by_cases positive : 0 < i
  · exact du (by omega) nd.1
  · exact dw (by omega) nd.2.1

theorem Retained.unique {f : ℕ} (a : Retained A s x l e) (b : Retained A s z n f)
    (valid : Valid A) (eq : tag s x l = tag s z n) : l = n ∧ x = z := by
  have len := le_antisymm (a.shorter valid b.first eq) (b.shorter valid a.first eq.symm)
  subst n
  exact ⟨rfl,sub_left_inj.mp (congrArg Prod.fst eq : x - (l/2) • s = z - (l/2) • s)⟩

end
end FormalDomains.Joint
end

section -- FormalDomains.Payment
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D X Y U V : Finset (ZMod M)} {c d y : ZMod M}
  {p q r s : ℕ}

theorem allocate {α : Type*} [DecidableEq α] {F G : Finset α}
    (fp : p ≤ F.card) (gq : q ≤ G.card) (tot : p+q ≤ (F ∪ G).card) :
    ∃ X ⊆ F, ∃ Y ⊆ G, X.card = p ∧ Y.card = q ∧ Disjoint X Y := by
  by_cases le : p ≤ (F \ G).card
  · obtain ⟨X,hx,cx⟩ := exists_subset_card_eq le
    obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq gq
    exact ⟨X,hx.trans sdiff_subset,Y,hy,cx,cy,sdiff_disjoint.mono hx hy⟩
  obtain ⟨X,hf,hx,cx⟩ := exists_subsuperset_card_eq sdiff_subset (le_of_not_ge le) fp
  have eq : X ∪ G = F ∪ G := by
    apply Subset.antisymm (union_subset_union hx (Subset.refl _))
    rw [← sdiff_union_self_eq_union (s:=F) (t:=G)]
    exact union_subset_union hf (Subset.refl _)
  have f := card_union_of_disjoint (disjoint_sdiff (s:=X) (t:=G))
  rw [union_sdiff_self_eq_union,eq,cx] at f
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show q ≤ (G\X).card by omega)
  exact ⟨X,hx,Y,hy.trans sdiff_subset,cx,cy,disjoint_sdiff.mono_right hy⟩

def Pay (A : Finset (ZMod M)) (c d : ZMod M) (D : Finset (ZMod M)) (p q : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = D.val.sum + p • c + q • d ∧
    w.card = D.card + p + q ∧ (0 < p+q → ¬w.Nodup)

namespace Pay

theorem none (sub : D ⊆ A) (c d : ZMod M) : Pay A c d D 0 0 :=
  ⟨D.val,Supported.of_sub sub,by simp,by simp,by simp⟩

theorem add (a : Pay A c d X p q) (b : Pay A c d Y r s) (disj : Disjoint X Y) :
    Pay A c d (X ∪ Y) (p+r) (q+s) := by
  obtain ⟨u,hu,su,cu,du⟩ := a
  obtain ⟨w,hw,sw,cw,dw⟩ := b
  refine ⟨u+w,hu.add hw,?_,?_,?_⟩
  · rw [Multiset.sum_add,su,sw,val_sum_id,val_sum_id,val_sum_id,sum_union disj,add_smul,add_smul]
    abel
  · rw [Multiset.card_add,cu,cw,card_union_of_disjoint disj]; omega
  · intro h nd
    obtain ⟨nu,nw,_⟩ := Multiset.nodup_add.mp nd
    by_cases left : 0 < p+q
    · exact du left nu
    · exact dw (by omega) nw

theorem more (h : Pay A c d X p q) (sub : X ⊆ D) (safe : D ⊆ A) :
    Pay A c d D p q := by
  have aug := (none (sdiff_subset.trans safe : D \ X ⊆ A) c d).add h sdiff_disjoint
  rwa [zero_add,zero_add,sdiff_union_of_subset sub] at aug

theorem first (d : ZMod M) (sub : X ⊆ outputs A c) : Pay A c d X X.card 0 := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub X.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem second (c : ZMod M) (sub : Y ⊆ outputs A d) : Pay A c d Y 0 Y.card := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub Y.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem single_pair (link : domain A d ⊆ outputs A c) (hy : y ∈ outputs A d) :
    Pay A c d {y} 1 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,eq⟩ := mem_image.mp (link hx)
  have ax := (mem_domain.mp ha).1
  have bx := (mem_domain.mp hx).1
  have mem : Supported A (a ::ₘ a ::ₘ x ::ₘ 0) := by
    apply Supported.cons ax
    apply Supported.cons ax
    exact Supported.cons bx (by intro u hu; simp at hu)
  refine ⟨_,mem,?_,by simp,by simp⟩
  simp only [Multiset.sum_cons,Multiset.sum_zero,one_smul,singleton_val,Multiset.sum_singleton]
  unfold step at eq ⊢
  linear_combination eq

theorem full_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d) :
    Pay A c d Y Y.card Y.card := by
  induction Y using Finset.induction_on with
  | empty => exact none (empty_subset _) c d
  | @insert y Y hy ih =>
    have p := single_pair link (sub (mem_insert_self ..))
    have q := ih ((subset_insert _ _).trans sub)
    have a := p.add q (disjoint_singleton_left.mpr hy)
    simpa [card_insert_of_notMem hy,add_comm] using a

theorem part_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d)
    (le : p ≤ Y.card) : Pay A c d Y p Y.card := by
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq le
  have a := second c (sdiff_subset.trans sub : Y \ F ⊆ outputs A d)
  have b := full_pair link (hf.trans sub)
  have f := a.add b sdiff_disjoint
  rwa [sdiff_union_of_subset hf,zero_add,card_sdiff_add_card_eq_card hf,cf] at f

theorem disjoint (sub : D ⊆ A)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) :
    Pay A c d D p q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (second c (hy.trans inter_subset_right)) disj
  rw [cx,cy,zero_add,add_zero] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

theorem linked (sub : D ⊆ A) (link : domain A d ⊆ outputs A c)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) (le : r ≤ q) :
    Pay A c d D (p+r) q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (part_pair link (hy.trans inter_subset_right) (show r ≤ Y.card by omega)) disj
  rw [cx,cy,zero_add] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

end Pay
end
end FormalDomains.Joint
end

section -- FormalDomains.Qualify
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D U V : Finset (ZMod M)} {c d : ZMod M}
  {a b n l u v w i j k : ℕ} {link : Bool}

def accept (link : Bool) (n a b l i j k : ℕ) : Bool :=
  let t := need n (l+a+b)
  let p := if link then a else a+t
  let q := b+t
  decide (p ≤ i ∧ q ≤ j ∧ p+q ≤ k)

def qualify (link : Bool) (n u v w a b l i j k : ℕ) : Bool :=
  accept link n a b l i j k &&
  accept link n b a (n-l) (u-i) (v-j) (w-k)

def kept (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) :=
  A.powerset.filter fun D => qualify link A.card U.card V.card (U ∪ V).card
    a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card

def good (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) (D : Finset (ZMod M)) : Prop :=
  accept link A.card a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card = true

theorem card_complement (sub : U ⊆ A) (D : Finset (ZMod M)) :
    ((A\D) ∩ U).card = U.card - (D ∩ U).card := by
  have eq : (A\D) ∩ U = U \ (D ∩ U) := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff,mem_inter]
    have := @sub x
    tauto
  rw [eq,card_sdiff_of_subset inter_subset_right]

theorem mem_kept (hu : U ⊆ A) (hv : V ⊆ A) :
    D ∈ kept A U V link a b ↔
      D ⊆ A ∧ good A U V link a b D ∧ good A U V link b a (A\D) := by
  rw [kept,mem_filter,mem_powerset,qualify,Bool.and_eq_true]
  apply and_congr_right
  intro sub
  rw [good,good,card_sdiff_of_subset sub,card_complement hu,
    card_complement hv,card_complement (union_subset hu hv)]

theorem complement_kept (hu : U ⊆ A) (hv : V ⊆ A)
    (h : D ∈ kept A U V link a b) : A\D ∈ kept A U V link b a := by
  rw [mem_kept hu hv] at h ⊢
  exact ⟨sdiff_subset,h.2.2,by rw [Finset.sdiff_sdiff_eq_self h.1]; exact h.2.1⟩

theorem kept_swap (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = (kept A U V link b a).card := by
  apply card_bij' (fun D _ => A\D) (fun D _ => A\D)
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1

def Linked (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) : Prop :=
  link = true → domain A d ⊆ outputs A c

theorem good_pay (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D)
    {t : ℕ} (ht : t ≤ need A.card (D.card+a+b)) : Pay A c d D (a+t) (b+t) := by
  cases link with
  | false =>
    simp only [good,accept,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
    apply Pay.disjoint sub <;> omega
  | true =>
    simp only [good,accept,if_true,decide_eq_true_eq] at h
    apply Pay.linked sub (extra rfl) <;> omega

theorem good_spend (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D) :
    Spend A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  intro t ht
  obtain ⟨w,hw,sw,cw,dw⟩ := good_pay sub extra h ht
  refine ⟨w,hw,?_,by omega,fun e => dw (by omega)⟩
  rw [sw,add_smul,add_smul,smul_add]
  abel

theorem retained (extra : Linked A c d link) (le : a+b ≤ 1)
    (h : D ∈ kept A (outputs A c) (outputs A d) link a b) :
    Retained A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  obtain ⟨sub,one,two⟩ := (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp h
  have t := good_spend sdiff_subset extra two
  rw [add_comm b a] at t
  refine ⟨le,good_spend sub extra one,_,_,?_,?_,t⟩
  · have eq : (A\D).val.sum + D.val.sum = A.val.sum := congrArg Prod.fst (val_complement sub)
    rw [← eq,smul_add,add_smul,add_smul]
    abel
  · have size := card_sdiff_add_card_eq_card sub
    omega

end
end FormalDomains.Joint
end

section -- FormalDomains.Binomial
namespace FormalDomains.Joint
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {F G A U V X Y Z W : Finset α}

def bySize (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (n+1), n.choose i * f i

omit [DecidableEq α] in
theorem sum_size (F : Finset α) (f : ℕ → ℕ) :
    ∑ S ∈ F.powerset, f S.card = bySize F.card f := by
  have maps : ∀ S ∈ F.powerset, S.card ∈ range (F.card+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h)))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i _
  rw [← powersetCard_eq_filter,sum_powersetCard,nsmul_eq_mul,Nat.cast_id]

theorem sum_parts (disj : Disjoint F G) (f : Finset α → ℕ) :
    ∑ D ∈ (F ∪ G).powerset, f D = ∑ P ∈ F.powerset, ∑ Q ∈ G.powerset, f (P ∪ Q) := by
  rw [← sum_product F.powerset G.powerset (fun p => f (p.1 ∪ p.2))]
  refine sum_bij' (fun D _ => (D ∩ F,D ∩ G)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro D _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro D hD
    exact (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have left := mem_powerset.mp a
    have right := mem_powerset.mp b
    apply Prod.ext
    · change (p.1 ∪ p.2) ∩ F = p.1
      rw [union_inter_distrib_right,inter_eq_left.mpr left,
        disjoint_iff_inter_eq_empty.mp (disj.symm.mono_left right),union_empty]
    · change (p.1 ∪ p.2) ∩ G = p.2
      rw [union_inter_distrib_right,inter_eq_left.mpr right,
        disjoint_iff_inter_eq_empty.mp (disj.mono_left left),empty_union]
  · intro D hD
    have e := (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
    exact congrArg f e.symm

def cells (u v s l : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  bySize l fun w => bySize u fun x => bySize v fun y => bySize s fun z =>
    f (w+(x+(y+z))) (x+z) (y+z) (x+(y+z))

theorem cell_formula (hx : X ⊆ U\V) (hy : Y ⊆ V\U)
    (hz : Z ⊆ U ∩ V) (hw : W ⊆ A\(U ∪ V)) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    let D := W ∪ (X ∪ (Y ∪ Z))
    f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card =
    f (W.card+(X.card+(Y.card+Z.card))) (X.card+Z.card) (Y.card+Z.card)
      (X.card+(Y.card+Z.card)) := by
  have xu : X ⊆ U := hx.trans sdiff_subset
  have yv : Y ⊆ V := hy.trans sdiff_subset
  have zu : Z ⊆ U := hz.trans inter_subset_left
  have zv : Z ⊆ V := hz.trans inter_subset_right
  have yzv := union_subset yv zv
  have xyz := union_subset_union xu yzv
  have xnv : Disjoint X V := sdiff_disjoint.mono_left hx
  have ynu : Disjoint Y U := sdiff_disjoint.mono_left hy
  have wnu : Disjoint W (U ∪ V) := sdiff_disjoint.mono_left hw
  have ueq : (W ∪ (X ∪ (Y ∪ Z))) ∩ U = X ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_left),
      disjoint_iff_inter_eq_empty.mp ynu,inter_eq_left.mpr xu,inter_eq_left.mpr zu,
      empty_union,empty_union]
  have veq : (W ∪ (X ∪ (Y ∪ Z))) ∩ V = Y ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_right),
      disjoint_iff_inter_eq_empty.mp xnv,inter_eq_left.mpr yzv,empty_union,empty_union]
  have beq : (W ∪ (X ∪ (Y ∪ Z))) ∩ (U ∪ V) = X ∪ (Y ∪ Z) := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp wnu,inter_eq_left.mpr xyz,empty_union]
  dsimp only
  rw [ueq,veq,beq,card_union_of_disjoint (wnu.mono_right xyz),
    card_union_of_disjoint (xnv.mono_right yzv),card_union_of_disjoint (ynu.mono_right zu),
    card_union_of_disjoint (xnv.mono_right zv)]

theorem sum_cells (hu : U ⊆ A) (hv : V ⊆ A) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ D ∈ A.powerset, f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card) =
      cells (U\V).card (V\U).card (U ∩ V).card (A\(U ∪ V)).card f := by
  have split (B C : Finset α) (sub : C ⊆ B) (g : Finset α → ℕ) :
      ∑ D ∈ B.powerset, g D = ∑ X ∈ (B\C).powerset, ∑ Y ∈ C.powerset, g (X ∪ Y) := by
    simpa only [sdiff_union_of_subset sub] using
      sum_parts (sdiff_disjoint (s:=C) (t:=B)) g
  rw [split A (U ∪ V) (union_subset hu hv),cells,← sum_size]
  apply sum_congr rfl
  intro W hw
  have uv : Disjoint (U\V) V := sdiff_disjoint
  have parts (g : Finset α → ℕ) :
      ∑ D ∈ (U ∪ V).powerset, g D = ∑ X ∈ (U\V).powerset, ∑ Z ∈ V.powerset, g (X ∪ Z) := by
    simpa only [sdiff_union_self_eq_union] using sum_parts uv g
  rw [parts,← sum_size]
  apply sum_congr rfl
  intro X hx
  have vv : V \ (U ∩ V) = V \ U := by
    rw [inter_comm,sdiff_inter_self_left]
  rw [split V (U ∩ V) inter_subset_right,vv,← sum_size]
  apply sum_congr rfl
  intro Y hy
  rw [← sum_size]
  apply sum_congr rfl
  intro Z hz
  exact cell_formula (mem_powerset.mp hx) (mem_powerset.mp hy)
    (mem_powerset.mp hz) (mem_powerset.mp hw) f

end
end FormalDomains.Joint
end

section -- FormalDomains.Bounds
namespace FormalDomains.Joint
open Finset
noncomputable section

def Cases (n t : ℕ) : Prop :=
  (t=6 ∧ 10 ≤ n ∧ n ≤ 14) ∨ (t=5 ∧ 10 ≤ n ∧ n ≤ 12) ∨ (t=4 ∧ n=10)

def count (link : Bool) (n u v s a b : ℕ) :=
  let w := u+v-s
  cells (u-s) (v-s) s (n-w) fun l i j k =>
    if qualify link n u v w a b l i j k then 1 else 0

theorem kept_count {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = count link A.card U.card V.card (U ∩ V).card a b := by
  have eq := card_union_add_card_inter U V
  have cu := card_sdiff_add_card_inter U V
  have cv := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at cv
  have f := sum_cells hu hv (fun l i j k =>
    if qualify link A.card U.card V.card (U ∪ V).card a b l i j k then 1 else 0)
  rw [kept,card_filter,count]
  rw [show U.card + V.card - (U ∩ V).card = (U ∪ V).card by omega,
    show U.card - (U ∩ V).card = (U\V).card by omega,
    show V.card - (U ∩ V).card = (V\U).card by omega,
    ← card_sdiff_of_subset (union_subset hu hv)]
  exact f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem lower (n t s : ℕ) (cases : Cases n t) (ov : s ≤ 2) (space : 6+t ≤ n+s) :
    7*2^n < 3*(count (t == 4) n 6 t s 0 0 + 2*count (t == 4) n 6 t s 1 0) := by
  rcases cases with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases s <;> decide +kernel

theorem kept_lower {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (six : U.card = 6) (cases : Cases A.card V.card)
    (ov : (U ∩ V).card ≤ 2) :
    7*2^A.card < 3*((kept A U V (V.card == 4) 0 0).card +
      2*(kept A U V (V.card == 4) 1 0).card) := by
  have h := card_le_card (union_subset hu hv)
  have f := card_union_add_card_inter U V
  rw [kept_count hu hv,kept_count hu hv,six]
  exact lower _ _ _ cases ov (by omega)

end
end FormalDomains.Joint
end

section -- FormalDomains.Images
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D E : Finset (ZMod M)} {c d s u v : ZMod M}
  {F G : Finset (Finset (ZMod M))} {e : ℕ} {x : Grid M} {link : Bool}

def mark (s u : ZMod M) (e : ℕ) (D : Finset (ZMod M)) :=
  tag s (D.val.sum+u) (D.card+e)

def layer (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) := F.image (mark s u e)

structure Sent (A : Finset (ZMod M)) (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) :
    Prop where
  sub : ∀ D ∈ F, D ⊆ A
  rep : ∀ D ∈ F, Retained A s (D.val.sum+u) (D.card+e) e

def reserve (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) (a b : ℕ) :=
  kept A (outputs A c) (outputs A d) link a b

theorem sent_base (h : Linked A c d link) :
    Sent A (c+d) 0 0 (reserve A c d link 0 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+0 ≤ 1) hd

theorem sent_first (h : Linked A c d link) :
    Sent A (c+d) c 1 (reserve A c d link 1 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 1+0 ≤ 1) hd

theorem sent_second (h : Linked A c d link) :
    Sent A (c+d) d 1 (reserve A c d link 0 1) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+1 ≤ 1) hd

namespace Sent

theorem card (a : Sent A s u e F) (valid : Valid A) : (layer s u e F).card = F.card := by
  apply card_image_of_injOn
  intro D hd E he eq
  obtain ⟨len,sum⟩ := (a.rep D hd).unique (a.rep E he) valid eq
  have se : D.val.sum = E.val.sum := add_right_cancel sum
  have le : D.card = E.card := Nat.add_right_cancel len
  exact same_subset (unique_of_valid valid) (a.sub _ hd) (a.sub _ he) (Prod.ext se le)

theorem disjoint (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (valid : Valid A) :
    Disjoint (layer s 0 0 F) (layer s u 1 G) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨E,he,e⟩ := mem_image.mp hy
  obtain ⟨len,sum⟩ := (b.rep _ he).unique (a.rep _ hd) valid e
  obtain ⟨w,hw,sw,cw,dw⟩ := (b.rep _ he).first.initial
  have word := subword_eq_of_valid valid (val_le_iff.mpr (a.sub D hd)) hw
    (by rw [cw,len,add_zero,card_val]) (by rw [sw,sum,add_zero])
  exact dw (by decide) (word.symm ▸ D.nodup)

def pick (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) (x : Grid M) :=
  if h : x ∈ layer s u e F then (mem_image.mp h).choose else ∅

theorem pick_spec (h : x ∈ layer s u e F) :
    pick s u e F x ∈ F ∧ mark s u e (pick s u e F x) = x := by
  rw [pick,dif_pos h]
  exact (mem_image.mp h).choose_spec

theorem match_pair (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A)
    (hx : x ∈ layer s u 1 F ∩ layer s v 1 G) :
    (pick s u 1 F x).card = (pick s v 1 G x).card ∧
    disp (pick s u 1 F x) (pick s v 1 G x) = v-u := by
  obtain ⟨hd,de⟩ := pick_spec (mem_inter.mp hx).1
  obtain ⟨he,ee⟩ := pick_spec (mem_inter.mp hx).2
  obtain ⟨len,sum⟩ := (a.rep _ hd).unique (b.rep _ he) valid (de.trans ee.symm)
  exact ⟨Nat.add_right_cancel len,by unfold disp; linear_combination sum⟩

def masks (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A) :
    Masks A (layer s u 1 F ∩ layer s v 1 G) (v-u) where
  left := pick s u 1 F
  right := pick s v 1 G
  first _ hx := a.sub _ (pick_spec (mem_inter.mp hx).1).1
  second _ hx := b.sub _ (pick_spec (mem_inter.mp hx).2).1
  length _ hx := (a.match_pair b valid hx).1
  sum _ hx := (a.match_pair b valid hx).2
  unique := by
    intro x hx y hy eq
    exact (pick_spec (mem_inter.mp hx).1).2.symm.trans
      ((congrArg (mark s u 1) eq).trans (pick_spec (mem_inter.mp hy).1).2)

theorem intersection [NeZero M] (a : Sent A s u 1 F) (b : Sent A s v 1 G) (board : Board A)
    (ne : u ≠ v) : density A (layer s u 1 F ∩ layer s v 1 G) < 1/3 := by
  let m := a.masks b board.valid
  have freeze : m.Frozen ∅ := by intro i hi j hj x hx; simp at hx
  have h := m.count (empty_subset _) freeze
  have k := m.fixed.balanced_strict board m.balanced (sub_ne_zero.mpr ne.symm)
  simp only [card_empty,pow_zero,one_mul,total,pos,neg,sdiff_empty] at h
  exact h.trans_lt k

theorem bound [NeZero M] {T : Finset (Finset (ZMod M))}
    (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (c : Sent A s v 1 T)
    (board : Board A) (short : M < 2^A.card) (ne : u ≠ v) :
    3*(F.card + G.card + T.card) < 7*2^A.card := by
  have cap := card_le_univ (layer s 0 0 F ∪ (layer s u 1 G ∪ layer s v 1 T))
  have dis := disjoint_union_right.mpr ⟨a.disjoint b board.valid,a.disjoint c board.valid⟩
  rw [card_union_of_disjoint dis,a.card board.valid,Fintype.card_prod,ZMod.card,ZMod.card] at cap
  have sum := card_union_add_card_inter (layer s u 1 G) (layer s v 1 T)
  rw [b.card board.valid,c.card board.valid] at sum
  have cross := b.intersection c board ne
  rw [density,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at cross
  have nat : 3*(layer s u 1 G ∩ layer s v 1 T).card < 2^A.card := by exact_mod_cast cross
  omega

end Sent
end
end FormalDomains.Joint
end

section -- FormalDomains.Link
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d a b x y : ZMod M}

def Common (A : Finset (ZMod M)) (c d x a b : ZMod M) : Prop :=
  a ∈ A ∧ b ∈ A ∧ step c a = x ∧ step d b = x

omit [NeZero M] in
theorem common_inputs (h : x ∈ outputs A c ∩ outputs A d) :
    ∃ a b, Common A c d x a b := by
  obtain ⟨l,r⟩ := mem_inter.mp h
  obtain ⟨a,ha,sa⟩ := mem_image.mp l
  obtain ⟨b,hb,sb⟩ := mem_image.mp r
  exact ⟨a,b,(mem_domain.mp ha).1,(mem_domain.mp hb).1,sa,sb⟩

omit [NeZero M] in
theorem Common.eq (h : Common A c d x a b) : (a-b)+(a-b) = c-d := by
  obtain ⟨_,_,u,v⟩ := h
  unfold step at u v
  linear_combination u - v

omit [NeZero M] in
theorem Common.ne (h : Common A c d x a b) (cd : c ≠ d) : a ≠ b := by
  intro e
  have f := h.eq
  rw [e,sub_self,zero_add] at f
  exact cd (sub_eq_zero.mp f.symm)

omit [NeZero M] in
theorem Common.different (h : Common A c d x a b) {u v : ZMod M}
    (l : Common A c d y u v) (board : Board A) (cd : c ≠ d) (xy : x ≠ y) : a-b ≠ u-v := by
  intro eq
  have same := (board.difference h.1 h.2.1 l.1 l.2.1 (h.ne cd) (l.ne cd) eq).1
  apply xy
  rw [← h.2.2.1,same,l.2.2.1]

theorem overlap (board : Board A) (cd : c ≠ d) :
    (outputs A c ∩ outputs A d).card ≤ 2 := by
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp gt
  obtain ⟨a,b,h⟩ := common_inputs hx
  obtain ⟨p,q,f⟩ := common_inputs hy
  obtain ⟨u,v,g⟩ := common_inputs hz
  have one := double_collision (f.eq.trans h.eq.symm) (f.different h board cd xy.symm)
  have two := double_collision (g.eq.trans h.eq.symm) (g.different h board cd xz.symm)
  have eq : p-q-(a-b) = u-v-(a-b) := ZMod.val_injective M (by omega)
  exact f.different g board cd yz (sub_left_inj.mp eq)

theorem link_four (board : Board A) (short : M < 2^A.card)
    (cd : c ≠ d) (six : (domain A c).card = 6) (four : (domain A d).card = 4)
    (size : A.card = 10) (paths : (starts A c).card ≤ 2) :
    domain A d ⊆ outputs A c := by
  have dis := disjoint_domains board short cd (by omega) (by omega)
  have full : domain A c ∪ outputs A c = A := by
    apply eq_of_subset_of_card_le (union_subset (domain_sub A c) (outputs_sub A c))
    have sum := card_union_add_card_inter (domain A c) (outputs A c)
    rw [outputs_card board,← ends_eq,ends_card board] at sum
    omega
  intro x hx
  have mem : x ∈ A := domain_sub A _ hx
  rw [← full] at mem
  exact (mem_union.mp mem).resolve_left (disjoint_left.mp dis.symm hx)

end
end FormalDomains.Joint
end

section -- FormalDomains.Main
namespace FormalDomains
open Finset FormalExchange FormalCenters Joint
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M}

theorem two_centers_of_link (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : Cases A.card (domain A d).card)
    (four : (domain A d).card = 4 → domain A d ⊆ outputs A c) : False := by
  let link := (outputs A d).card == 4
  have extra : Linked A c d link := by
    intro eq
    apply four
    rw [← outputs_card board]
    exact eq_of_beq eq
  have slim := (sent_base extra).bound (sent_first extra) (sent_second extra) board short hne
  unfold reserve at slim
  have same := kept_swap (outputs_sub A c) (outputs_sub A d) link 1 0
  have big := kept_lower (outputs_sub A c) (outputs_sub A d)
    ((outputs_card board c).trans hc) (by rwa [outputs_card board]) (overlap board hne)
  change 7*2^A.card < 3*((kept A (outputs A c) (outputs A d) link 0 0).card +
    2*(kept A (outputs A c) (outputs A d) link 1 0).card) at big
  omega

theorem two_centers (board : Board A) (short : M < 2^A.card)
    (paths : ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
      ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
      ((domain A d).card = 4 ∧ A.card = 10)) : False := by
  apply two_centers_of_link board short hne hc range
  intro four
  exact link_four board short hne hc four (by omega) (paths c hc)

end
end FormalDomains
end

end Renneson

theorem solution : type_of% @Renneson.FormalDomains.two_centers := @Renneson.FormalDomains.two_centers
